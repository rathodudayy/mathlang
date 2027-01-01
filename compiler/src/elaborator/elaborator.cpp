#include "mathlang.hpp"
#include "bigint.hpp"
#include "sha256.hpp"
#include <algorithm>
#include <cstdio>
#include <functional>
#include <iterator>
#include <map>
#include <set>
#include <unordered_map>

namespace mathlang {

// Frozen Layer 0 opcodes (0x01..0x11 ONLY - zero domain shortcuts!)
static constexpr uint8_t OP_DECL_DUMMY  = 0x01;
static constexpr uint8_t OP_PUSH_VAR    = 0x02;
static constexpr uint8_t OP_PUSH_TERM   = 0x03;
static constexpr uint8_t OP_STORE_EXPR  = 0x04;
static constexpr uint8_t OP_LOAD_EXPR   = 0x05;
static constexpr uint8_t OP_PUSH_HYP    = 0x06;
static constexpr uint8_t OP_STORE_PROOF = 0x07;
static constexpr uint8_t OP_LOAD_PROOF  = 0x08;
static constexpr uint8_t OP_APPLY_AXIOM = 0x09;
static constexpr uint8_t OP_APPLY_THM   = 0x0A;
static constexpr uint8_t OP_CAST_CONV   = 0x0B;
static constexpr uint8_t OP_CONV_REFL   = 0x0C;
static constexpr uint8_t OP_CONV_SYM    = 0x0D;
static constexpr uint8_t OP_CONV_TRANS  = 0x0E;
static constexpr uint8_t OP_CONV_CONG   = 0x0F;
static constexpr uint8_t OP_CONV_UNFOLD = 0x10;
static constexpr uint8_t OP_END_PROOF   = 0x11;

static void put_u16le(std::vector<uint8_t>& b, uint16_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
}
static void put_u32le(std::vector<uint8_t>& b, uint32_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
    b.push_back(uint8_t(v >> 16)); b.push_back(uint8_t(v >> 24));
}
static void put_uvar(std::vector<uint8_t>& b, uint64_t v) {
    do {
        uint8_t byte = uint8_t(v & 0x7Fu); v >>= 7;
        if (v > 0) byte |= 0x80u;
        b.push_back(byte);
    } while (v > 0);
}
static size_t uvar_size(uint64_t v) {
    size_t n = 1; while (v >= 0x80) { v >>= 7; n++; } return n;
}

struct ENode {
    bool is_var = false;
    uint32_t id = 0;
    std::vector<ENode> args;
    bool operator==(const ENode& o) const { return is_var == o.is_var && id == o.id && args == o.args; }
    bool operator!=(const ENode& o) const { return !(*this == o); }
    bool operator<(const ENode& o) const {
        if (is_var != o.is_var) return is_var < o.is_var;
        if (id != o.id) return id < o.id;
        return args < o.args;
    }
};

static ENode mk_var(uint32_t i) { return {true, i, {}}; }
static ENode mk_app(uint32_t t, std::vector<ENode> a) { return {false, t, std::move(a)}; }

static ENode subst_enode(const ENode& n, const std::vector<ENode>& sub) {
    if (n.is_var) return sub.at(n.id);
    std::vector<ENode> a; a.reserve(n.args.size());
    for (const auto& ch : n.args) a.push_back(subst_enode(ch, sub));
    return mk_app(n.id, std::move(a));
}

static bool match_enode(const ENode& pat, const ENode& val, std::map<uint32_t, ENode>& env) {
    if (pat.is_var) {
        auto it = env.find(pat.id);
        if (it == env.end()) { env[pat.id] = val; return true; }
        return it->second == val;
    }
    if (val.is_var || pat.id != val.id || pat.args.size() != val.args.size()) return false;
    for (size_t i = 0; i < pat.args.size(); i++) {
        if (!match_enode(pat.args[i], val.args[i], env)) return false;
    }
    return true;
}

// Proof IR item separating expression trees from opcodes for 2-pass DAG sharing
struct ProofIR {
    bool is_expr = false;
    ENode expr;
    std::vector<uint8_t> raw;
};

struct SpineNode {
    std::string kind; // "step" | "have" | "calc" | "calc_step" | "induction" | "branch" | "tactic"
    std::string name;
    std::string idea;
    std::string statement;
    std::string tactic;
    int line = 0;
    int depth = 0;
    size_t ir_start = 0;
    size_t ir_end = 0;
    size_t byte_size = 0;
    size_t raw_bytes = 0;
    size_t op_count = 0;
    std::vector<SpineNode> children;
};

static std::string el_json_esc(const std::string& s) {
    std::string o; o.reserve(s.size() + 4);
    for (unsigned char c : s) {
        switch (c) {
        case '"': o += "\\\""; break;
        case '\\': o += "\\\\"; break;
        case '\n': o += "\\n"; break;
        case '\r': o += "\\r"; break;
        case '\t': o += "\\t"; break;
        default:
            if (c < 0x20) { char b[8]; std::snprintf(b, sizeof(b), "\\u%04x", c); o += b; }
            else o.push_back(char(c));
        }
    }
    return o;
}

class Elaborator {
public:
    Elaborator(const Program& spec, const CompiledSpec& cs, const ProofDeclStub& proof)
        : spec_(spec), cs_(cs), proof_(proof) {}

    ElaboratedProof run() {
        std::string short_name = proof_.name;
        auto dot = short_name.rfind('.');
        if (dot != std::string::npos) short_name = short_name.substr(dot + 1);
        const SpecStmt* tgt_stmt = nullptr;
        for (const auto& t : spec_.theorems) {
            if (t.name == proof_.name || t.name == short_name) { tgt_stmt = &t; break; }
        }
        if (!tgt_stmt) throw CompileError("proof target theorem '" + proof_.name + "' not found in spec", proof_.loc);
        target_name_ = tgt_stmt->name;

        for (size_t i = 0; i < tgt_stmt->binders.size(); i++) {
            var_env_[tgt_stmt->binders[i].name] = uint32_t(i);
            local_is_bound_.push_back(tgt_stmt->binders[i].is_bound);
            local_sort_.push_back(tgt_stmt->binders[i].sort);
        }
        for (size_t i = 0; i < proof_.binders.size(); i++) var_env_[proof_.binders[i].name] = uint32_t(i);
        for (size_t i = 0; i < tgt_stmt->hyps.size(); i++) {
            ENode he = lower_expr(tgt_stmt->hyps[i].second, var_env_);
            hyp_map_[tgt_stmt->hyps[i].first] = {uint32_t(i), he};
            if (i < proof_.hyps.size()) hyp_map_[proof_.hyps[i].first] = {uint32_t(i), he};
        }
        for (const auto& d : spec_.defs) defs_by_idx_[cs_.term_idx.at(d.name)] = &d;
        for (const auto& t : spec_.terms) term_name_[cs_.term_idx.at(t.name)] = t.name;
        for (const auto& d : spec_.defs) term_name_[cs_.term_idx.at(d.name)] = d.name;

        for (const auto& ax : spec_.axioms) register_stmt(ax, true);
        for (const auto& th : spec_.theorems) {
            if (th.name != target_name_) register_stmt(th, false);
        }
        detect_eq_helpers();

        ENode spec_goal = lower_expr(tgt_stmt->concl, var_env_);
        ENode proof_goal = lower_expr(proof_.concl, var_env_);
        if (spec_goal != proof_goal)
            throw CompileError("proof statement does not match target theorem '" + target_name_ + "' in spec", proof_.loc);

        collect_defs_in_expr(spec_goal);
        std::vector<SpineNode> spine_roots;
        if (proof_.is_by_block) prove_goal_with_tactics(spec_goal, proof_.tactics, &spine_roots, 0);
        else {
            SpineNode sn;
            sn.kind = "tactic";
            sn.tactic = "exact";
            sn.statement = show_enode(spec_goal);
            sn.line = proof_.loc.line;
            sn.depth = 0;
            sn.ir_start = ir_.size();
            prove_by_exact_expr(spec_goal, proof_.proof_expr);
            sn.ir_end = ir_.size();
            spine_roots.push_back(std::move(sn));
        }
        size_t pre_end_ir = ir_.size();
        emit_raw(OP_END_PROOF);

        // Compute raw (uncompressed) stream size for comparison
        // Hash-consed interning for O(unique_nodes) 2-pass DAG sharing (bit-for-bit identical MPB1 output)
        struct InternNode {
            bool is_var = false;
            uint32_t id = 0;
            std::vector<uint32_t> args;
            bool operator==(const InternNode& o) const { return is_var == o.is_var && id == o.id && args == o.args; }
        };
        struct InternHash {
            size_t operator()(const InternNode& n) const {
                size_t h = (size_t(n.is_var) << 31) ^ (size_t(n.id) * 0x9e3779b97f4a7c15ULL);
                for (uint32_t a : n.args) h ^= size_t(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::vector<InternNode> nodes;
        std::vector<size_t> node_cost;
        std::unordered_map<InternNode, uint32_t, InternHash> intern_map;
        std::function<uint32_t(const ENode&)> intern = [&](const ENode& n) -> uint32_t {
            InternNode key; key.is_var = n.is_var; key.id = n.id;
            if (!n.is_var) {
                key.args.reserve(n.args.size());
                for (const auto& a : n.args) key.args.push_back(intern(a));
            }
            auto it = intern_map.find(key);
            if (it != intern_map.end()) return it->second;
            uint32_t nid = uint32_t(nodes.size());
            size_t c = 1 + uvar_size(key.id);
            for (uint32_t a : key.args) c += node_cost[a];
            nodes.push_back(key);
            node_cost.push_back(c);
            intern_map.emplace(std::move(key), nid);
            return nid;
        };

        size_t raw_ops_size = 0;
        std::vector<uint32_t> ir_roots(ir_.size(), UINT32_MAX);
        for (size_t i = 0; i < ir_.size(); i++) {
            if (ir_[i].is_expr) {
                uint32_t nid = intern(ir_[i].expr);
                ir_roots[i] = nid;
                raw_ops_size += node_cost[nid];
            } else {
                raw_ops_size += ir_[i].raw.size();
            }
        }

        // Propagate exact occurrence counts top-down in O(unique_nodes)
        std::vector<uint64_t> occ(nodes.size(), 0);
        for (uint32_t rid : ir_roots) if (rid != UINT32_MAX) occ[rid]++;
        for (size_t i = nodes.size(); i-- > 0; ) {
            if (occ[i] == 0) continue;
            for (uint32_t ch : nodes[i].args) occ[ch] += occ[i];
        }
        std::vector<uint8_t> should_cache(nodes.size(), 0);
        for (size_t i = 0; i < nodes.size(); i++) {
            if (nodes[i].is_var || nodes[i].args.empty()) continue;
            uint64_t cnt = occ[i];
            size_t cost = node_cost[i];
            // Only cache when net byte savings are strictly positive: (cnt - 1) * cost > 2 * cnt + 1
            if (cnt >= 2 && cost >= 4 && (cnt - 1) * uint64_t(cost) > 2 * cnt + 1) should_cache[i] = 1;
        }
        std::vector<uint8_t> ops;
        std::vector<uint32_t> slot_of(nodes.size(), UINT32_MAX);
        uint32_t next_slot = 0, store_cnt = 0, load_cnt = 0;
        size_t emitted_op_cnt = 0;
        std::function<void(uint32_t)> emit_dag = [&](uint32_t nid) {
            if (slot_of[nid] != UINT32_MAX) {
                ops.push_back(OP_LOAD_EXPR); put_uvar(ops, slot_of[nid]); load_cnt++; emitted_op_cnt++; return;
            }
            const auto& n = nodes[nid];
            if (!n.is_var) {
                for (uint32_t a : n.args) emit_dag(a);
                ops.push_back(OP_PUSH_TERM); put_uvar(ops, n.id); emitted_op_cnt++;
            } else {
                ops.push_back(OP_PUSH_VAR); put_uvar(ops, n.id); emitted_op_cnt++;
            }
            if (should_cache[nid]) {
                uint32_t sl = next_slot++;
                slot_of[nid] = sl;
                // STORE + immediate LOAD guarantees slot is marked used even if parent caching collapses later uses!
                ops.push_back(OP_STORE_EXPR); store_cnt++; emitted_op_cnt++;
                ops.push_back(OP_LOAD_EXPR); put_uvar(ops, sl); load_cnt++; emitted_op_cnt++;
            }
        };
        std::vector<size_t> cum_bytes(ir_.size() + 1, 0);
        std::vector<size_t> cum_raw(ir_.size() + 1, 0);
        std::vector<size_t> cum_ops(ir_.size() + 1, 0);
        for (size_t i = 0; i < ir_.size(); i++) {
            size_t rdelta = 0;
            if (ir_[i].is_expr) {
                rdelta = node_cost[ir_roots[i]];
                emit_dag(ir_roots[i]);
            } else {
                rdelta = ir_[i].raw.size();
                ops.insert(ops.end(), ir_[i].raw.begin(), ir_[i].raw.end());
                emitted_op_cnt++;
            }
            cum_bytes[i + 1] = ops.size();
            cum_raw[i + 1] = cum_raw[i] + rdelta;
            cum_ops[i + 1] = emitted_op_cnt;
        }

        // Pack canonical MPB1
        std::vector<std::array<uint8_t, 32>> dep_list(used_deps_.begin(), used_deps_.end());
        std::vector<std::array<uint8_t, 32>> ax_list(used_axioms_.begin(), used_axioms_.end());
        std::sort(dep_list.begin(), dep_list.end());
        std::sort(ax_list.begin(), ax_list.end());

        std::vector<uint8_t> body;
        put_uvar(body, dep_list.size());
        for (const auto& h : dep_list) body.insert(body.end(), h.begin(), h.end());
        put_uvar(body, ax_list.size());
        for (const auto& h : ax_list) body.insert(body.end(), h.begin(), h.end());
        put_uvar(body, ops.size());
        body.insert(body.end(), ops.begin(), ops.end());

        std::vector<uint8_t> mpb;
        mpb.insert(mpb.end(), {'M','P','B','1'});
        put_u16le(mpb, 1); put_u16le(mpb, 0);
        mpb.insert(mpb.end(), cs_.spec_hash.begin(), cs_.spec_hash.end());
        auto thm_hash = cs_.thm_hashes.at(target_name_);
        mpb.insert(mpb.end(), thm_hash.begin(), thm_hash.end());
        put_u32le(mpb, uint32_t(76 + body.size()));
        mpb.insert(mpb.end(), body.begin(), body.end());

        Sha256 psh; psh.update_tag("PROF"); psh.update(mpb.data(), mpb.size());
        std::string proof_hex = Sha256::to_hex(psh.finalize());
        size_t full_bytes = mpb.size();
        size_t raw_full = 76 + body.size() - ops.size() + raw_ops_size;
        size_t ops_body_bytes = cum_bytes[pre_end_ir];

        // Compute Proof Spine metrics & anti-slop lint (Layer 1 metadata only)
        size_t milestone_cnt = 0;
        size_t idea_cnt = proof_.idea.empty() ? 0 : 1;
        if (!tgt_stmt->meta.idea.empty()) idea_cnt++;
        int max_depth = 0;
        size_t max_unm_bytes = 0;
        size_t max_unm_raw = 0;
        size_t max_unm_ops = 0;
        std::function<void(SpineNode&)> fill_spine = [&](SpineNode& n) {
            if (n.ir_end > ir_.size()) n.ir_end = ir_.size();
            if (n.ir_start > n.ir_end) n.ir_start = n.ir_end;
            n.byte_size = cum_bytes[n.ir_end] - cum_bytes[n.ir_start];
            n.raw_bytes = cum_raw[n.ir_end] - cum_raw[n.ir_start];
            n.op_count = cum_ops[n.ir_end] - cum_ops[n.ir_start];
            if (n.depth > max_depth) max_depth = n.depth;
            if (!n.idea.empty()) idea_cnt++;
            if (n.kind == "step" || n.kind == "have" || n.kind == "calc_step" || n.kind == "branch") milestone_cnt++;
            size_t ch_b = 0, ch_r = 0, ch_o = 0;
            for (auto& ch : n.children) {
                fill_spine(ch);
                ch_b += ch.byte_size;
                ch_r += ch.raw_bytes;
                ch_o += ch.op_count;
            }
            if (n.children.empty()) {
                if (n.byte_size > max_unm_bytes) max_unm_bytes = n.byte_size;
                if (n.raw_bytes > max_unm_raw) max_unm_raw = n.raw_bytes;
                if (n.op_count > max_unm_ops) max_unm_ops = n.op_count;
            } else {
                size_t own_b = (n.byte_size > ch_b) ? (n.byte_size - ch_b) : 0;
                size_t own_r = (n.raw_bytes > ch_r) ? (n.raw_bytes - ch_r) : 0;
                size_t own_o = (n.op_count > ch_o) ? (n.op_count - ch_o) : 0;
                if (own_b > max_unm_bytes) max_unm_bytes = own_b;
                if (own_r > max_unm_raw) max_unm_raw = own_r;
                if (own_o > max_unm_ops) max_unm_ops = own_o;
            }
        };
        for (auto& rn : spine_roots) fill_spine(rn);

        std::vector<std::string> reasons;
        if (max_unm_bytes > 2048) {
            reasons.push_back("single un-milestoned segment emits " + std::to_string(max_unm_bytes) + " op bytes (limit 2048)");
        }
        if (ops_body_bytes > 1024 && milestone_cnt == 0) {
            reasons.push_back("proof emits " + std::to_string(ops_body_bytes) + " op bytes with 0 named milestones");
        }
        if (max_depth > 8) {
            reasons.push_back("tactic nesting depth " + std::to_string(max_depth) + " exceeds limit 8");
        }
        std::string read_status = reasons.empty() ? "REVIEWABLE" : "OPAQUE";

        double comp_pct = 0.0;
        if (raw_full > 0 && full_bytes <= raw_full) {
            comp_pct = double((raw_full - full_bytes) * 1000ULL / raw_full) / 10.0;
        }
        std::string thm_idea = !proof_.idea.empty() ? proof_.idea : tgt_stmt->meta.idea;
        std::string sp_json = serialize_spine(
            target_name_, thm_idea, show_enode(spec_goal),
            cs_.spec_hash_hex, Sha256::to_hex(thm_hash), proof_hex,
            full_bytes, raw_full, ops_body_bytes, comp_pct,
            dep_list, ax_list,
            milestone_cnt, idea_cnt, max_depth,
            max_unm_bytes, max_unm_raw, max_unm_ops,
            read_status, reasons, spine_roots);

        ElaboratedProof ep;
        ep.thm_name = target_name_;
        ep.msp1_bytes = cs_.msp1_bytes;
        ep.raw_proof_bytes_no_dag = raw_full;
        ep.mpb1_bytes = std::move(mpb);
        ep.spec_hash_hex = cs_.spec_hash_hex;
        ep.theorem_hash_hex = Sha256::to_hex(thm_hash);
        ep.proof_hash_hex = std::move(proof_hex);
        ep.store_expr_count = store_cnt;
        ep.load_expr_count = load_cnt;
        ep.spine_json = std::move(sp_json);
        ep.readability_status = std::move(read_status);
        return ep;
    }

private:
    struct StmtInfo {
        bool is_axiom = false;
        std::string name;
        uint32_t spec_idx = 0;
        std::array<uint8_t, 32> hash{};
        std::vector<FormalBinder> binders;
        std::vector<ENode> hyps;
        ENode concl;
    };
    struct HaveInfo { uint32_t slot = 0; ENode expr; };
    struct HypInfo  { uint32_t idx = 0; ENode expr; };

    const Program& spec_;
    const CompiledSpec& cs_;
    const ProofDeclStub& proof_;
    std::string target_name_;

    std::map<std::string, uint32_t> var_env_;
    std::vector<bool> local_is_bound_;
    std::vector<std::string> local_sort_;
    std::map<std::string, HypInfo> hyp_map_;
    std::map<std::string, HaveInfo> have_map_;
    std::map<uint32_t, const SpecDef*> defs_by_idx_;
    std::map<uint32_t, std::string> term_name_;
    std::map<std::string, StmtInfo> stmts_;

    uint32_t eq_term_idx_ = UINT32_MAX;
    const StmtInfo* eq_refl_ = nullptr;
    const StmtInfo* eq_symm_ = nullptr;
    const StmtInfo* eq_trans_ = nullptr;
    std::vector<const StmtInfo*> eq_congs_;

    std::vector<ProofIR> ir_;
    std::set<std::array<uint8_t, 32>> used_deps_, used_axioms_;
    std::set<std::string> used_defs_;
    uint32_t next_proof_slot_ = 0;

    void collect_defs_in_expr(const ENode& n) {
        if (n.is_var) return;
        auto dit = defs_by_idx_.find(n.id);
        if (dit != defs_by_idx_.end()) used_defs_.insert(dit->second->name);
        for (const auto& ch : n.args) collect_defs_in_expr(ch);
    }

    static std::string tactic_kind_label(const TacticStep& t) {
        switch (t.kind) {
        case TacticStep::Exact: return "exact";
        case TacticStep::Apply: return t.name.empty() ? "apply" : ("apply " + t.name);
        case TacticStep::Have: return t.is_step ? ("step " + t.name) : ("have " + t.name);
        case TacticStep::Unfold: return "unfold " + t.name;
        case TacticStep::Refl: return "refl";
        case TacticStep::Symm: return "symm";
        case TacticStep::Trans: return "trans";
        case TacticStep::Cong: return "cong";
        case TacticStep::Rw: return (t.reverse ? "rw <- " : "rw ") + t.name;
        case TacticStep::Calc: return "calc (" + std::to_string(t.calc_steps.size()) + " steps)";
        case TacticStep::Ring: return "ring";
        case TacticStep::NatRing: return "nat_ring";
        case TacticStep::NatBin: return "nat_bin";
        case TacticStep::AcRefl: return "ac_refl";
        case TacticStep::Induction: return "induction " + t.name;
        case TacticStep::DecideFinite: return "decide_finite";
        case TacticStep::Linarith: return "linarith";
        case TacticStep::OrderedRing: return "ordered_ring";
        case TacticStep::FieldSimp: return "field_simp";
        }
        return "tactic";
    }

    static std::string summarize_tactics(const std::vector<TacticPtr>& tacs) {
        if (tacs.empty()) return "";
        if (tacs.size() == 1) return tactic_kind_label(*tacs[0]);
        return tactic_kind_label(*tacs[0]) + "; ... (" + std::to_string(tacs.size()) + " tactics)";
    }

    static void dump_spine_node(std::string& o, const SpineNode& n, int indent) {
        std::string pad(size_t(indent), ' ');
        o += pad + "{\n";
        o += pad + "  \"kind\": \"" + el_json_esc(n.kind) + "\",\n";
        o += pad + "  \"name\": \"" + el_json_esc(n.name) + "\",\n";
        o += pad + "  \"idea\": \"" + el_json_esc(n.idea) + "\",\n";
        o += pad + "  \"statement\": \"" + el_json_esc(n.statement) + "\",\n";
        o += pad + "  \"tactic\": \"" + el_json_esc(n.tactic) + "\",\n";
        o += pad + "  \"line\": " + std::to_string(n.line) + ",\n";
        o += pad + "  \"depth\": " + std::to_string(n.depth) + ",\n";
        o += pad + "  \"byte_size\": " + std::to_string(n.byte_size) + ",\n";
        o += pad + "  \"raw_bytes\": " + std::to_string(n.raw_bytes) + ",\n";
        o += pad + "  \"op_count\": " + std::to_string(n.op_count) + ",\n";
        o += pad + "  \"children\": [";
        if (!n.children.empty()) {
            o += "\n";
            for (size_t i = 0; i < n.children.size(); i++) {
                if (i) o += ",\n";
                dump_spine_node(o, n.children[i], indent + 4);
            }
            o += "\n" + pad + "  ";
        }
        o += "]\n" + pad + "}";
    }

    std::string serialize_spine(
        const std::string& thm_name,
        const std::string& idea,
        const std::string& statement,
        const std::string& spec_hex,
        const std::string& thm_hex,
        const std::string& proof_hex,
        size_t byte_size,
        size_t raw_bytes,
        size_t ops_bytes,
        double comp_pct,
        const std::vector<std::array<uint8_t, 32>>& dep_list,
        const std::vector<std::array<uint8_t, 32>>& ax_list,
        size_t milestone_cnt,
        size_t idea_cnt,
        int max_depth,
        size_t max_unm_bytes,
        size_t max_unm_raw,
        size_t max_unm_ops,
        const std::string& read_status,
        const std::vector<std::string>& reasons,
        const std::vector<SpineNode>& roots) const {
        std::string o;
        o += "{\n";
        o += "  \"schema\": \"mathlang-spine-v1\",\n";
        o += "  \"theorem_name\": \"" + el_json_esc(thm_name) + "\",\n";
        o += "  \"idea\": \"" + el_json_esc(idea) + "\",\n";
        o += "  \"statement\": \"" + el_json_esc(statement) + "\",\n";
        o += "  \"spec_hash\": \"" + spec_hex + "\",\n";
        o += "  \"theorem_hash\": \"" + thm_hex + "\",\n";
        o += "  \"proof_hash\": \"" + proof_hex + "\",\n";
        o += "  \"byte_size\": " + std::to_string(byte_size) + ",\n";
        o += "  \"raw_bytes\": " + std::to_string(raw_bytes) + ",\n";
        o += "  \"ops_bytes\": " + std::to_string(ops_bytes) + ",\n";
        char pct_buf[32]; std::snprintf(pct_buf, sizeof(pct_buf), "%.1f", comp_pct);
        o += "  \"compression_pct\": " + std::string(pct_buf) + ",\n";
        o += "  \"direct_axioms\": [";
        for (size_t i = 0; i < ax_list.size(); i++) {
            if (i) o += ", ";
            std::string hx = Sha256::to_hex(ax_list[i]);
            std::string nm;
            for (const auto& [k, si] : stmts_) if (si.is_axiom && si.hash == ax_list[i]) { nm = k; break; }
            o += "{\"name\": \"" + el_json_esc(nm) + "\", \"hash\": \"" + hx + "\"}";
        }
        o += "],\n";
        o += "  \"direct_deps\": [";
        for (size_t i = 0; i < dep_list.size(); i++) {
            if (i) o += ", ";
            std::string hx = Sha256::to_hex(dep_list[i]);
            std::string nm;
            for (const auto& [k, si] : stmts_) if (!si.is_axiom && si.hash == dep_list[i]) { nm = k; break; }
            o += "{\"name\": \"" + el_json_esc(nm) + "\", \"hash\": \"" + hx + "\"}";
        }
        o += "],\n";
        o += "  \"definitions\": [";
        bool first_def = true;
        for (const auto& dn : used_defs_) {
            if (!first_def) o += ", ";
            first_def = false;
            std::string d_idea;
            for (const auto& sd : spec_.defs) if (sd.name == dn) { d_idea = sd.meta.idea; break; }
            o += "{\"name\": \"" + el_json_esc(dn) + "\", \"idea\": \"" + el_json_esc(d_idea) + "\"}";
        }
        o += "],\n";
        o += "  \"metrics\": {\n";
        o += "    \"milestone_count\": " + std::to_string(milestone_cnt) + ",\n";
        o += "    \"idea_count\": " + std::to_string(idea_cnt) + ",\n";
        o += "    \"max_depth\": " + std::to_string(max_depth) + ",\n";
        o += "    \"max_unmilestoned_bytes\": " + std::to_string(max_unm_bytes) + ",\n";
        o += "    \"max_unmilestoned_raw_bytes\": " + std::to_string(max_unm_raw) + ",\n";
        o += "    \"max_unmilestoned_ops\": " + std::to_string(max_unm_ops) + ",\n";
        o += "    \"readability_status\": \"" + el_json_esc(read_status) + "\",\n";
        o += "    \"readability_reasons\": [";
        for (size_t i = 0; i < reasons.size(); i++) {
            if (i) o += ", ";
            o += "\"" + el_json_esc(reasons[i]) + "\"";
        }
        o += "]\n  },\n";
        o += "  \"milestones\": [";
        if (!roots.empty()) {
            o += "\n";
            for (size_t i = 0; i < roots.size(); i++) {
                if (i) o += ",\n";
                dump_spine_node(o, roots[i], 4);
            }
            o += "\n  ";
        }
        o += "]\n}\n";
        return o;
    }

    void emit_raw(uint8_t op) { ProofIR p; p.raw = {op}; ir_.push_back(std::move(p)); }
    void emit_raw_uvar(uint8_t op, uint64_t a) { ProofIR p; p.raw = {op}; put_uvar(p.raw, a); ir_.push_back(std::move(p)); }
    void emit_raw_buf(const std::vector<uint8_t>& b) { ProofIR p; p.raw = b; ir_.push_back(std::move(p)); }
    void emit_expr(const ENode& n) { ProofIR p; p.is_expr = true; p.expr = n; ir_.push_back(std::move(p)); }

    std::string show_enode(const ENode& n) const {
        if (n.is_var) {
            for (const auto& [k, v] : var_env_) if (v == n.id) return k;
            return "v" + std::to_string(n.id);
        }
        auto it = term_name_.find(n.id);
        std::string s = (it != term_name_.end()) ? it->second : ("t" + std::to_string(n.id));
        if (n.args.empty()) return s;
        s += "(";
        for (size_t i = 0; i < n.args.size(); i++) { if (i) s += ", "; s += show_enode(n.args[i]); }
        return s + ")";
    }

    ENode lower_expr(const FExprPtr& e, const std::map<std::string, uint32_t>& env) {
        if (e->kind == FormalExpr::Var) {
            auto it = env.find(e->name);
            if (it == env.end()) {
                auto tit = cs_.term_idx.find(e->name);
                if (tit != cs_.term_idx.end()) return mk_app(tit->second, {});
                throw CompileError("unbound variable or unknown symbol '" + e->name + "' in proof", e->loc);
            }
            return mk_var(it->second);
        }
        if (e->kind == FormalExpr::IntConst) {
            auto zit = cs_.term_idx.find("zero"), sit = cs_.term_idx.find("succ");
            if (zit == cs_.term_idx.end() || sit == cs_.term_idx.end())
                throw CompileError("integer literal requires zero/succ in spec", e->loc);
            uint64_t v = 0;
            for (char c : e->name) {
                if (c == '_') continue;
                if (v > (UINT64_MAX - 9ULL) / 10ULL)
                    throw CompileError("integer literal overflow", e->loc);
                v = v * 10 + uint64_t(c - '0');
            }
            uint32_t zid = zit->second, sid = sit->second;
            auto b0it = cs_.term_idx.find("bit0"), b1it = cs_.term_idx.find("bit1");
            if (v > 10 && b0it != cs_.term_idx.end() && b1it != cs_.term_idx.end()) {
                uint32_t b0id = b0it->second, b1id = b1it->second;
                auto mk_bin = [&](auto& self_fn, uint64_t n) -> ENode {
                    if (n == 0) return mk_app(zid, {});
                    if (n == 1) return mk_app(sid, {mk_app(zid, {})});
                    uint32_t tid = (n & 1ULL) ? b1id : b0id;
                    return mk_app(tid, {self_fn(self_fn, n >> 1)});
                };
                return mk_bin(mk_bin, v);
            }
            ENode cur = mk_app(zid, {});
            for (uint64_t k = 0; k < v; k++) cur = mk_app(sid, {cur});
            return cur;
        }
        if (e->kind == FormalExpr::BinderApp) {
            auto tit = cs_.term_idx.find(e->name);
            if (tit == cs_.term_idx.end()) throw CompileError("unknown binder '" + e->name + "'", e->loc);
            auto eit = env.find(e->var_name);
            if (eit == env.end()) throw CompileError("quantified var '" + e->var_name + "' not bound in scope", e->loc);
            return mk_app(tit->second, {mk_var(eit->second), lower_expr(e->args[0], env)});
        }
        auto tit = cs_.term_idx.find(e->name);
        if (tit == cs_.term_idx.end()) throw CompileError("unknown term/def '" + e->name + "' in proof", e->loc);
        std::vector<ENode> args;
        for (const auto& a : e->args) args.push_back(lower_expr(a, env));
        return mk_app(tit->second, std::move(args));
    }

    ENode lower_def_body(const SpecDef& d) {
        std::map<std::string, uint32_t> denv;
        for (size_t i = 0; i < d.params.size(); i++) denv[d.params[i].name] = uint32_t(i);
        for (size_t j = 0; j < d.dummies.size(); j++) denv[d.dummies[j].name] = uint32_t(d.params.size() + j);
        return lower_expr(d.body, denv);
    }

    void register_stmt(const SpecStmt& st, bool is_ax) {
        std::map<std::string, uint32_t> env;
        for (size_t i = 0; i < st.binders.size(); i++) env[st.binders[i].name] = uint32_t(i);
        StmtInfo si;
        si.is_axiom = is_ax; si.name = st.name;
        si.spec_idx = cs_.stmt_idx.at(st.name);
        si.hash = is_ax ? cs_.axiom_hashes.at(st.name) : cs_.thm_hashes.at(st.name);
        si.binders = st.binders;
        for (const auto& h : st.hyps) si.hyps.push_back(lower_expr(h.second, env));
        si.concl = lower_expr(st.concl, env);
        stmts_[st.name] = std::move(si);
    }

    void detect_eq_helpers() {
        auto it = cs_.term_idx.find("eq");
        if (it != cs_.term_idx.end()) eq_term_idx_ = it->second;
        if (eq_term_idx_ == UINT32_MAX) return;
        for (const auto& [nm, st] : stmts_) {
            if (st.concl.is_var || st.concl.id != eq_term_idx_ || st.concl.args.size() != 2) continue;
            if (st.hyps.empty() && st.binders.size() == 1 && st.concl.args[0] == mk_var(0) && st.concl.args[1] == mk_var(0)) {
                if (!eq_refl_) eq_refl_ = &st;
            } else if (st.hyps.size() == 1 && st.binders.size() == 2 && !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_ &&
                       st.hyps[0].args[0] == mk_var(0) && st.hyps[0].args[1] == mk_var(1) &&
                       st.concl.args[0] == mk_var(1) && st.concl.args[1] == mk_var(0)) {
                if (!eq_symm_) eq_symm_ = &st;
            } else if (st.hyps.size() == 2 && st.binders.size() == 3 &&
                       !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_ &&
                       !st.hyps[1].is_var && st.hyps[1].id == eq_term_idx_ &&
                       st.hyps[0].args[0] == mk_var(0) && st.hyps[0].args[1] == mk_var(1) &&
                       st.hyps[1].args[0] == mk_var(1) && st.hyps[1].args[1] == mk_var(2) &&
                       st.concl.args[0] == mk_var(0) && st.concl.args[1] == mk_var(2)) {
                if (!eq_trans_) eq_trans_ = &st;
            } else if (st.hyps.size() == 2 && st.binders.size() == 4 &&
                       !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_ &&
                       !st.hyps[1].is_var && st.hyps[1].id == eq_term_idx_ &&
                       st.hyps[0].args[0] == mk_var(0) && st.hyps[0].args[1] == mk_var(1) &&
                       st.hyps[1].args[0] == mk_var(2) && st.hyps[1].args[1] == mk_var(3) &&
                       !st.concl.args[0].is_var && !st.concl.args[1].is_var &&
                       st.concl.args[0].id == st.concl.args[1].id &&
                       st.concl.args[0].args.size() == 2 && st.concl.args[1].args.size() == 2 &&
                       st.concl.args[0].args[0] == mk_var(0) && st.concl.args[0].args[1] == mk_var(2) &&
                       st.concl.args[1].args[0] == mk_var(1) && st.concl.args[1].args[1] == mk_var(3)) {
                eq_congs_.push_back(&st);
            } else if (st.hyps.size() == 1 && st.binders.size() == 2 &&
                       !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_ &&
                       st.hyps[0].args[0] == mk_var(0) && st.hyps[0].args[1] == mk_var(1) &&
                       !st.concl.args[0].is_var && !st.concl.args[1].is_var &&
                       st.concl.args[0].id == st.concl.args[1].id &&
                       st.concl.args[0].args.size() == 1 && st.concl.args[1].args.size() == 1 &&
                       st.concl.args[0].args[0] == mk_var(0) && st.concl.args[1].args[0] == mk_var(1)) {
                eq_congs_.push_back(&st);
            }
        }
    }

    uint32_t alloc_dummy(const std::string& sort_name, const std::string& label) {
        auto it = var_env_.find(label);
        if (it != var_env_.end() && local_is_bound_[it->second]) return it->second;
        uint32_t sidx = cs_.sort_idx.at(sort_name);
        emit_raw_uvar(OP_DECL_DUMMY, sidx);
        uint32_t id = uint32_t(local_is_bound_.size());
        local_is_bound_.push_back(true);
        local_sort_.push_back(sort_name);
        var_env_[label] = id;
        return id;
    }

    ENode unfold_once(const ENode& n, const std::vector<uint32_t>& dvars = {}) {
        const SpecDef& d = *defs_by_idx_.at(n.id);
        std::vector<ENode> sub = n.args;
        for (uint32_t dv : dvars) sub.push_back(mk_var(dv));
        return subst_enode(lower_def_body(d), sub);
    }

    bool is_def(const ENode& n, const std::string& filter = "") const {
        if (n.is_var) return false;
        auto it = defs_by_idx_.find(n.id);
        return it != defs_by_idx_.end() && (filter.empty() || it->second->name == filter);
    }

    bool try_emit_conv(const ENode& lhs, const ENode& rhs, const std::string& def_filter,
                       const std::map<std::string, std::vector<uint32_t>>& dummy_map,
                       int depth, std::vector<uint8_t>& buf) {
        if (lhs == rhs) { buf.push_back(OP_CONV_REFL); return true; }
        if (depth <= 0) return false;
        if (!lhs.is_var && !rhs.is_var && lhs.id == rhs.id && lhs.args.size() == rhs.args.size()) {
            std::vector<uint8_t> sub_buf; sub_buf.push_back(OP_CONV_CONG);
            bool ok = true;
            for (size_t i = 0; i < lhs.args.size(); i++) {
                if (!try_emit_conv(lhs.args[i], rhs.args[i], def_filter, dummy_map, depth - 1, sub_buf)) { ok = false; break; }
            }
            if (ok) { buf.insert(buf.end(), sub_buf.begin(), sub_buf.end()); return true; }
        }
        auto get_dvars = [&](const ENode& nd, std::vector<uint32_t>& out) -> bool {
            const SpecDef& d = *defs_by_idx_.at(nd.id);
            if (d.dummies.empty()) { out.clear(); return true; }
            auto it = dummy_map.find(d.name);
            if (it == dummy_map.end() || it->second.size() != d.dummies.size()) return false;
            out = it->second; return true;
        };
        if (is_def(lhs, def_filter)) {
            std::vector<uint32_t> dvs;
            if (get_dvars(lhs, dvs)) {
                std::vector<uint8_t> sub_buf;
                sub_buf.push_back(OP_CONV_UNFOLD); put_uvar(sub_buf, dvs.size());
                for (uint32_t v : dvs) put_uvar(sub_buf, v);
                if (try_emit_conv(unfold_once(lhs, dvs), rhs, def_filter, dummy_map, depth - 1, sub_buf)) {
                    buf.insert(buf.end(), sub_buf.begin(), sub_buf.end()); return true;
                }
            }
        }
        if (is_def(rhs, def_filter)) {
            std::vector<uint32_t> dvs;
            if (get_dvars(rhs, dvs)) {
                std::vector<uint8_t> sub_buf;
                sub_buf.push_back(OP_CONV_SYM);
                sub_buf.push_back(OP_CONV_UNFOLD); put_uvar(sub_buf, dvs.size());
                for (uint32_t v : dvs) put_uvar(sub_buf, v);
                if (try_emit_conv(unfold_once(rhs, dvs), lhs, def_filter, dummy_map, depth - 1, sub_buf)) {
                    buf.insert(buf.end(), sub_buf.begin(), sub_buf.end()); return true;
                }
            }
        }
        return false;
    }

    bool cast_proof_to(const ENode& have_node, const ENode& want_node, const std::string& def_filter = "",
                       const std::map<std::string, std::vector<uint32_t>>& dummy_map = {}) {
        if (have_node == want_node) return true;
        std::vector<uint8_t> cbuf;
        if (!try_emit_conv(have_node, want_node, def_filter, dummy_map, 10, cbuf)) return false;
        emit_expr(want_node);
        emit_raw(OP_CAST_CONV);
        emit_raw_buf(cbuf);
        return true;
    }

    void emit_apply_stmt(const StmtInfo& st, const std::vector<ENode>& sub) {
        for (const auto& a : sub) emit_expr(a);
        if (st.is_axiom) { used_axioms_.insert(st.hash); emit_raw_uvar(OP_APPLY_AXIOM, st.spec_idx); }
        else { used_deps_.insert(st.hash); emit_raw_uvar(OP_APPLY_THM, st.spec_idx); }
    }

    bool try_prove_def_eq(const ENode& goal, const std::vector<std::string>& unfolds) {
        if (!eq_refl_ || goal.is_var || goal.id != eq_term_idx_) return false;
        const ENode& l = goal.args[0], &r = goal.args[1];
        if (l == r) { emit_apply_stmt(*eq_refl_, {l}); return true; }
        std::vector<uint8_t> cbuf;
        std::string f = unfolds.size() == 1 ? unfolds[0] : "";
        if (try_emit_conv(l, r, f, {}, 10, cbuf)) {
            emit_apply_stmt(*eq_refl_, {r});
            emit_expr(goal);
            emit_raw(OP_CAST_CONV);
            emit_raw(OP_CONV_CONG);
            emit_raw(OP_CONV_SYM);
            emit_raw_buf(cbuf);
            emit_raw(OP_CONV_REFL);
            return true;
        }
        return false;
    }

    bool emit_proof_ref(const std::string& nm, ENode& out_node) {
        auto hy = hyp_map_.find(nm);
        if (hy != hyp_map_.end()) { emit_raw_uvar(OP_PUSH_HYP, hy->second.idx); out_node = hy->second.expr; return true; }
        auto hv = have_map_.find(nm);
        if (hv != have_map_.end()) { emit_raw_uvar(OP_LOAD_PROOF, hv->second.slot); out_node = hv->second.expr; return true; }
        return false;
    }

    // Recursive congruence-lifting rewrite: rewrites `L` -> `R` using `lem_name` at root or ANY nested child!
    bool try_prove_rw_eq(const ENode& L, const ENode& R, const std::string& lem_name, bool rev,
                         const std::vector<FExprPtr>& explicit_args, SrcLoc loc) {
        if (L == R) {
            if (!eq_refl_) return false;
            emit_apply_stmt(*eq_refl_, {L});
            return true;
        }
        auto get_root = [&](const ENode& tl, const ENode& tr) -> bool {
            auto try_ref = [&](const std::string& nm) -> bool {
                size_t si = ir_.size();
                ENode en;
                if (!emit_proof_ref(nm, en)) return false;
                if (!en.is_var && en.id == eq_term_idx_) {
                    ENode el = rev ? en.args[1] : en.args[0];
                    ENode er = rev ? en.args[0] : en.args[1];
                    if (el == tl && er == tr) {
                        if (rev) {
                            if (!eq_symm_) throw CompileError("rw <- requires eq_symm", loc);
                            emit_apply_stmt(*eq_symm_, {en.args[0], en.args[1]});
                        }
                        return true;
                    }
                }
                ir_.resize(si); return false;
            };
            if (try_ref(lem_name)) return true;
            auto sit = stmts_.find(lem_name);
            if (sit == stmts_.end()) return false;
            const StmtInfo& st = sit->second;
            if (!st.hyps.empty() || st.concl.is_var || st.concl.id != eq_term_idx_) return false;
            std::vector<ENode> sub;
            if (!explicit_args.empty()) {
                if (explicit_args.size() != st.binders.size()) return false;
                for (const auto& a : explicit_args) sub.push_back(lower_expr(a, var_env_));
            } else {
                std::map<uint32_t, ENode> env;
                const ENode& pl = rev ? st.concl.args[1] : st.concl.args[0];
                const ENode& pr = rev ? st.concl.args[0] : st.concl.args[1];
                if (!match_enode(pl, tl, env) || !match_enode(pr, tr, env)) return false;
                for (size_t i = 0; i < st.binders.size(); i++) {
                    if (!env.count(uint32_t(i))) return false;
                    sub.push_back(env[uint32_t(i)]);
                }
            }
            ENode sl = subst_enode(st.concl.args[0], sub), sr = subst_enode(st.concl.args[1], sub);
            if ((rev ? sr : sl) != tl || (rev ? sl : sr) != tr) return false;
            emit_apply_stmt(st, sub);
            if (rev) {
                if (!eq_symm_) throw CompileError("rw <- requires eq_symm", loc);
                emit_apply_stmt(*eq_symm_, {sl, sr});
            }
            return true;
        };
        if (get_root(L, R)) return true;
        if (!L.is_var && !R.is_var && L.id == R.id && L.args.size() == R.args.size()) {
            for (const auto* cg : eq_congs_) {
                if (cg->concl.args[0].id != L.id || cg->concl.args[0].args.size() != L.args.size()) continue;
                size_t si = ir_.size(); auto sax = used_axioms_, sdp = used_deps_;
                if (L.args.size() == 2) {
                    if (try_prove_rw_eq(L.args[0], R.args[0], lem_name, rev, explicit_args, loc) &&
                        try_prove_rw_eq(L.args[1], R.args[1], lem_name, rev, explicit_args, loc)) {
                        emit_apply_stmt(*cg, {L.args[0], R.args[0], L.args[1], R.args[1]});
                        return true;
                    }
                } else if (L.args.size() == 1) {
                    if (try_prove_rw_eq(L.args[0], R.args[0], lem_name, rev, explicit_args, loc)) {
                        emit_apply_stmt(*cg, {L.args[0], R.args[0]});
                        return true;
                    }
                }
                ir_.resize(si); used_axioms_ = sax; used_deps_ = sdp;
            }
        }
        return false;
    }

    void apply_named_lemma(const ENode& goal, const std::string& nm,
                           const std::vector<FExprPtr>& explicit_args,
                           const std::vector<std::string>& using_hyps, SrcLoc loc) {
        ENode ref_node;
        if (using_hyps.empty() && explicit_args.empty() && emit_proof_ref(nm, ref_node)) {
            if (!cast_proof_to(ref_node, goal))
                throw CompileError("goal mismatch applying '" + nm + "': expected " + show_enode(goal) + ", got " + show_enode(ref_node), loc);
            return;
        }
        auto st = stmts_.find(nm);
        if (st == stmts_.end()) throw CompileError("unknown lemma, axiom, or hypothesis '" + nm + "'", loc);
        const StmtInfo& si = st->second;
        if (si.hyps.size() != using_hyps.size())
            throw CompileError("lemma '" + nm + "' expects " + std::to_string(si.hyps.size()) + " hypotheses via 'using', got " + std::to_string(using_hyps.size()), loc);

        std::vector<ENode> sub;
        if (!explicit_args.empty()) {
            if (explicit_args.size() != si.binders.size())
                throw CompileError("wrong number of arguments to '" + nm + "'", loc);
            for (const auto& a : explicit_args) sub.push_back(lower_expr(a, var_env_));
        } else {
            std::map<uint32_t, ENode> env;
            if (!match_enode(si.concl, goal, env))
                throw CompileError("lemma '" + nm + "' conclusion " + show_enode(si.concl) + " does not unify with goal " + show_enode(goal), loc);
            for (size_t i = 0; i < si.binders.size(); i++) {
                if (!env.count(uint32_t(i))) throw CompileError("could not infer binder argument for '" + nm + "'", loc);
                sub.push_back(env[uint32_t(i)]);
            }
        }
        // Emit hypotheses onto Proof stack in exact order
        for (size_t j = 0; j < using_hyps.size(); j++) {
            ENode exp_h = subst_enode(si.hyps[j], sub);
            ENode got_h;
            if (!emit_proof_ref(using_hyps[j], got_h))
                throw CompileError("unknown hypothesis/local lemma '" + using_hyps[j] + "'", loc);
            if (!cast_proof_to(got_h, exp_h))
                throw CompileError("hypothesis '" + using_hyps[j] + "' mismatch: expected " + show_enode(exp_h) + ", got " + show_enode(got_h), loc);
        }
        ENode produced = subst_enode(si.concl, sub);
        emit_apply_stmt(si, sub);
        if (!cast_proof_to(produced, goal))
            throw CompileError("goal mismatch after applying '" + nm + "': expected " + show_enode(goal) + ", got " + show_enode(produced), loc);
    }

    void prove_by_exact_expr(const ENode& goal, const FExprPtr& pe) {
        if (pe->kind == FormalExpr::Var) apply_named_lemma(goal, pe->name, {}, {}, pe->loc);
        else if (pe->kind == FormalExpr::Call) apply_named_lemma(goal, pe->name, pe->args, {}, pe->loc);
        else throw CompileError("unsupported proof term", pe->loc);
    }

    ENode unfold_def_everywhere(const ENode& n, const std::string& dname, const std::vector<uint32_t>& dvs) {
        if (n.is_var) return n;
        if (is_def(n, dname)) {
            const SpecDef& d = *defs_by_idx_.at(n.id);
            if (d.dummies.empty() || dvs.size() == d.dummies.size()) {
                return unfold_def_everywhere(unfold_once(n, dvs), dname, dvs);
            }
        }
        std::vector<ENode> a;
        for (const auto& ch : n.args) a.push_back(unfold_def_everywhere(ch, dname, dvs));
        return mk_app(n.id, std::move(a));
    }

    void prove_calc(const ENode& goal, const std::vector<CalcStep>& steps, SrcLoc loc,
                    std::vector<SpineNode>* out_spine = nullptr, int depth = 0) {
        if (steps.empty()) throw CompileError("empty calc block", loc);
        if (goal.is_var || goal.id != eq_term_idx_) throw CompileError("calc block requires an equality goal", loc);
        if (!eq_trans_ && steps.size() > 1) throw CompileError("multi-step calc requires eq_trans in spec", loc);

        ENode cur_lhs = lower_expr(steps[0].lhs, var_env_);
        if (cur_lhs != goal.args[0])
            throw CompileError("calc start " + show_enode(cur_lhs) + " does not match goal LHS " + show_enode(goal.args[0]), steps[0].loc);

        ENode prev_rhs = cur_lhs;
        for (size_t i = 0; i < steps.size(); i++) {
            ENode step_lhs = (i == 0) ? cur_lhs : prev_rhs;
            ENode step_rhs = lower_expr(steps[i].rhs, var_env_);
            if (out_spine) {
                SpineNode cs_node;
                cs_node.kind = "calc_step";
                cs_node.name = "step_" + std::to_string(i + 1);
                cs_node.idea = steps[i].idea;
                cs_node.statement = show_enode(step_lhs) + " = " + show_enode(step_rhs);
                cs_node.tactic = summarize_tactics(steps[i].tactic);
                cs_node.line = steps[i].loc.line;
                cs_node.depth = depth;
                cs_node.ir_start = ir_.size();
                prove_goal_with_tactics(mk_app(eq_term_idx_, {step_lhs, step_rhs}), steps[i].tactic, &cs_node.children, depth + 1);
                if (i > 0) emit_apply_stmt(*eq_trans_, {cur_lhs, prev_rhs, step_rhs});
                cs_node.ir_end = ir_.size();
                out_spine->push_back(std::move(cs_node));
            } else {
                prove_goal_with_tactics(mk_app(eq_term_idx_, {step_lhs, step_rhs}), steps[i].tactic, nullptr, depth + 1);
                if (i > 0) emit_apply_stmt(*eq_trans_, {cur_lhs, prev_rhs, step_rhs});
            }
            prev_rhs = step_rhs;
        }
        if (!cast_proof_to(mk_app(eq_term_idx_, {cur_lhs, prev_rhs}), goal))
            throw CompileError("calc ended at " + show_enode(prev_rhs) + " instead of goal RHS " + show_enode(goal.args[1]), loc);
    }

    void prove_goal_with_tactics(const ENode& original_goal, const std::vector<TacticPtr>& tactics,
                                 std::vector<SpineNode>* out_spine = nullptr, int depth = 0) {
        ENode goal = original_goal;
        struct Wrap {
            enum Kind { DefCast, Symm } kind;
            ENode from, to;
            std::string def_name;
            std::map<std::string, std::vector<uint32_t>> dummy_map;
        };
        std::vector<Wrap> wraps;
        std::vector<std::string> pending_unfolds;
        bool closed = false;

        for (size_t ti = 0; ti < tactics.size(); ti++) {
            const auto& t = tactics[ti];
            if (closed) throw CompileError("unreachable tactic after goal was already closed", t->loc);
            SpineNode sn;
            bool record_sn = (out_spine != nullptr);
            if (record_sn) {
                sn.line = t->loc.line;
                sn.depth = depth;
                sn.idea = t->idea;
                sn.statement = show_enode(goal);
                sn.tactic = tactic_kind_label(*t);
                sn.ir_start = ir_.size();
            }
            switch (t->kind) {
            case TacticStep::Have: {
                ENode hgoal = lower_expr(t->expr, var_env_);
                if (record_sn) {
                    sn.kind = t->is_step ? "step" : "have";
                    sn.name = t->name;
                    sn.statement = show_enode(hgoal);
                    sn.tactic = summarize_tactics(t->sub);
                }
                prove_goal_with_tactics(hgoal, t->sub, record_sn ? &sn.children : nullptr, depth + 1);
                uint32_t slot = next_proof_slot_++;
                emit_raw(OP_STORE_PROOF);
                have_map_[t->name] = {slot, hgoal};
                break;
            }
            case TacticStep::Unfold: {
                if (record_sn) { sn.kind = "tactic"; sn.name = t->name; }
                used_defs_.insert(t->name);
                std::vector<uint32_t> dvs;
                std::map<std::string, std::vector<uint32_t>> dmap;
                auto tit = cs_.term_idx.find(t->name);
                if (tit != cs_.term_idx.end() && defs_by_idx_.count(tit->second)) {
                    const SpecDef& d = *defs_by_idx_.at(tit->second);
                    if (!d.dummies.empty()) {
                        for (size_t j = 0; j < d.dummies.size(); j++) {
                            std::string dname = (j < t->dummies.size()) ? t->dummies[j] : ("_d_" + d.name + "_" + std::to_string(j));
                            dvs.push_back(alloc_dummy(d.dummies[j].sort, dname));
                        }
                        dmap[d.name] = dvs;
                    }
                }
                ENode next_goal = unfold_def_everywhere(goal, t->name, dvs);
                if (next_goal == goal)
                    throw CompileError("unfold '" + t->name + "' did not match any subterm in goal " + show_enode(goal), t->loc);
                wraps.push_back({Wrap::DefCast, next_goal, goal, t->name, dmap});
                pending_unfolds.push_back(t->name);
                goal = next_goal;
                break;
            }
            case TacticStep::Refl: {
                if (record_sn) sn.kind = "tactic";
                if (!try_prove_def_eq(goal, pending_unfolds))
                    throw CompileError("refl failed: " + show_enode(goal) + " is not reflexively/definitionally equal", t->loc);
                closed = true;
                break;
            }
            case TacticStep::Symm: {
                if (record_sn) sn.kind = "tactic";
                if (!eq_symm_ || goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("symm requires eq_symm and an equality goal", t->loc);
                ENode flipped = mk_app(eq_term_idx_, {goal.args[1], goal.args[0]});
                wraps.push_back({Wrap::Symm, flipped, goal, "", {}});
                goal = flipped;
                break;
            }
            case TacticStep::Trans: {
                if (record_sn) sn.kind = "tactic";
                if (!eq_trans_ || goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("trans requires eq_trans and an equality goal", t->loc);
                ENode mid = lower_expr(t->expr, var_env_);
                ENode g1 = mk_app(eq_term_idx_, {goal.args[0], mid});
                ENode g2 = mk_app(eq_term_idx_, {mid, goal.args[1]});
                if (!t->sub.empty()) {
                    prove_goal_with_tactics(g1, t->sub, record_sn ? &sn.children : nullptr, depth + 1);
                    std::vector<TacticPtr> rest(tactics.begin() + long(ti) + 1, tactics.end());
                    prove_goal_with_tactics(g2, rest, record_sn ? &sn.children : nullptr, depth + 1);
                } else {
                    if (ti + 2 >= tactics.size())
                        throw CompileError("trans requires sub-proofs for both halves (or use 'trans mid by { ... };')", t->loc);
                    prove_goal_with_tactics(g1, {tactics[ti + 1]}, record_sn ? &sn.children : nullptr, depth + 1);
                    std::vector<TacticPtr> rest(tactics.begin() + long(ti) + 2, tactics.end());
                    prove_goal_with_tactics(g2, rest, record_sn ? &sn.children : nullptr, depth + 1);
                }
                emit_apply_stmt(*eq_trans_, {goal.args[0], mid, goal.args[1]});
                closed = true;
                ti = tactics.size(); // consumed remaining tactics
                break;
            }
            case TacticStep::Cong: {
                if (record_sn) sn.kind = "tactic";
                if (goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("cong requires an equality goal", t->loc);
                const ENode& l = goal.args[0], &r = goal.args[1];
                if (l.is_var || r.is_var || l.id != r.id || l.args.size() != r.args.size())
                    throw CompileError("cong failed: head symbols differ in " + show_enode(goal), t->loc);
                const StmtInfo* matched = nullptr;
                for (const auto* cg : eq_congs_) {
                    if (cg->concl.args[0].id == l.id && cg->concl.args[0].args.size() == l.args.size()) { matched = cg; break; }
                }
                if (!matched) throw CompileError("no congruence lemma in spec for head '" + term_name_[l.id] + "'", t->loc);
                std::vector<TacticPtr> rest(tactics.begin() + long(ti) + 1, tactics.end());
                if (l.args.size() == 1) {
                    prove_goal_with_tactics(mk_app(eq_term_idx_, {l.args[0], r.args[0]}), rest, record_sn ? &sn.children : nullptr, depth + 1);
                    emit_apply_stmt(*matched, {l.args[0], r.args[0]});
                } else if (l.args.size() == 2) {
                    ENode g0 = mk_app(eq_term_idx_, {l.args[0], r.args[0]});
                    ENode g1 = mk_app(eq_term_idx_, {l.args[1], r.args[1]});
                    if (l.args[1] == r.args[1]) {
                        prove_goal_with_tactics(g0, rest, record_sn ? &sn.children : nullptr, depth + 1);
                        emit_apply_stmt(*eq_refl_, {l.args[1]});
                    } else if (l.args[0] == r.args[0]) {
                        emit_apply_stmt(*eq_refl_, {l.args[0]});
                        prove_goal_with_tactics(g1, rest, record_sn ? &sn.children : nullptr, depth + 1);
                    } else {
                        if (rest.size() < 2) throw CompileError("cong on two differing args expects two sub-tactics", t->loc);
                        prove_goal_with_tactics(g0, {rest[0]}, record_sn ? &sn.children : nullptr, depth + 1);
                        std::vector<TacticPtr> r2(rest.begin() + 1, rest.end());
                        prove_goal_with_tactics(g1, r2, record_sn ? &sn.children : nullptr, depth + 1);
                    }
                    emit_apply_stmt(*matched, {l.args[0], r.args[0], l.args[1], r.args[1]});
                } else {
                    throw CompileError("cong only supports unary/binary terms", t->loc);
                }
                closed = true;
                ti = tactics.size();
                break;
            }
            case TacticStep::Apply:
                if (record_sn) { sn.kind = "tactic"; sn.name = t->name; }
                apply_named_lemma(goal, t->name, t->args, t->using_hyps, t->loc);
                closed = true;
                break;
            case TacticStep::Exact:
                if (record_sn) sn.kind = "tactic";
                prove_by_exact_expr(goal, t->expr);
                closed = true;
                break;
            case TacticStep::Rw:
                if (record_sn) { sn.kind = "tactic"; sn.name = t->name; }
                if (goal.is_var || goal.id != eq_term_idx_) throw CompileError("rw requires an equality goal", t->loc);
                if (!try_prove_rw_eq(goal.args[0], goal.args[1], t->name, t->reverse, t->args, t->loc))
                    throw CompileError("rw '" + t->name + "' failed to rewrite " + show_enode(goal.args[0]) + " to " + show_enode(goal.args[1]), t->loc);
                closed = true;
                break;
            case TacticStep::Calc:
                if (record_sn) sn.kind = "calc";
                prove_calc(goal, t->calc_steps, t->loc, record_sn ? &sn.children : nullptr, depth + 1);
                closed = true;
                break;
            case TacticStep::Ring:
            case TacticStep::NatRing:
            case TacticStep::AcRefl:
                if (record_sn) sn.kind = "tactic";
                if (goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("ring/nat_ring/ac_refl requires an equality goal", t->loc);
                prove_ring_eq(goal, t->kind, pending_unfolds, t->loc);
                closed = true;
                break;
            case TacticStep::NatBin:
                if (record_sn) sn.kind = "tactic";
                if (goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("nat_bin requires an equality goal", t->loc);
                prove_nat_bin_eq(goal, t->loc);
                closed = true;
                break;
            case TacticStep::Induction:
                if (record_sn) { sn.kind = "induction"; sn.name = t->name; }
                if (goal.is_var || goal.id != eq_term_idx_)
                    throw CompileError("induction requires an equality goal", t->loc);
                prove_induction(goal, t->name, t->dummies, t->sub, t->sub2, t->loc, record_sn ? &sn.children : nullptr, depth + 1);
                closed = true;
                break;
            case TacticStep::DecideFinite:
                if (record_sn) sn.kind = "tactic";
                prove_decide_finite(goal, t->loc);
                closed = true;
                break;
            case TacticStep::Linarith:
                if (record_sn) sn.kind = "tactic";
                prove_linarith(goal, t->loc);
                closed = true;
                break;
            case TacticStep::OrderedRing:
                if (record_sn) sn.kind = "tactic";
                prove_ordered_ring(goal, t->loc);
                closed = true;
                break;
            case TacticStep::FieldSimp:
                if (record_sn) sn.kind = "tactic";
                prove_field_simp(goal, t->loc);
                closed = true;
                break;
            }
            if (record_sn) {
                sn.ir_end = ir_.size();
                out_spine->push_back(std::move(sn));
            }
        }
        if (!closed) throw CompileError("proof ended with unsolved goal: " + show_enode(goal), proof_.loc);
        for (size_t i = wraps.size(); i > 0; i--) {
            const auto& w = wraps[i - 1];
            if (w.kind == Wrap::Symm) {
                emit_apply_stmt(*eq_symm_, {w.from.args[0], w.from.args[1]});
            } else {
                if (!cast_proof_to(w.from, w.to, w.def_name, w.dummy_map))
                    throw CompileError("failed to justify definitional unfold of '" + w.def_name + "'", proof_.loc);
            }
        }
    }

    // =========================================================================
    // LAYER 1 TACTICS: `induction` (Minimal Peano) & `decide_finite` (Finite Countermodels)
    // Emit ONLY primitive 17-opcode MPB1 streams - zero Layer 0 changes!
    // =========================================================================
    static ENode replace_var_enode(const ENode& n, uint32_t old_v, uint32_t new_v) {
        if (n.is_var) return (n.id == old_v) ? mk_var(new_v) : n;
        std::vector<ENode> a; a.reserve(n.args.size());
        for (const auto& ch : n.args) a.push_back(replace_var_enode(ch, old_v, new_v));
        return mk_app(n.id, std::move(a));
    }
    static ENode replace_var_with_expr(const ENode& n, uint32_t old_v, const ENode& rep) {
        if (n.is_var) return (n.id == old_v) ? rep : n;
        std::vector<ENode> a; a.reserve(n.args.size());
        for (const auto& ch : n.args) a.push_back(replace_var_with_expr(ch, old_v, rep));
        return mk_app(n.id, std::move(a));
    }
    static bool contains_var(const ENode& n, uint32_t v) {
        if (n.is_var) return n.id == v;
        for (const auto& ch : n.args) if (contains_var(ch, v)) return true;
        return false;
    }

    const StmtInfo* find_stmt(const std::string& nm) const {
        auto it = stmts_.find(nm);
        return (it == stmts_.end()) ? nullptr : &it->second;
    }

    const StmtInfo* find_cong_for(uint32_t tid, size_t arity) const {
        for (const auto* cg : eq_congs_) {
            if (cg->concl.args[0].id == tid && cg->concl.args[0].args.size() == arity) return cg;
        }
        return nullptr;
    }

    // Emit proof of sb_*(k, t, expr) = subst(expr, k -> t)
    ENode emit_sb_reduce(const std::string& sb_nm, const ENode& t, uint32_t k_id, const ENode& expr, SrcLoc loc) {
        const StmtInfo* sb_var_s = find_stmt("sb_var");
        const StmtInfo* sb_const_s = find_stmt("sb_const");
        const StmtInfo* sb_succ_s = find_stmt("sb_succ");
        const StmtInfo* sb_add_s = find_stmt("sb_add");
        const StmtInfo* sb_mul_s = find_stmt("sb_mul");
        const StmtInfo* sb_op_s = find_stmt("sb_op");
        uint32_t sb_id = cs_.term_idx.at(sb_nm);
        ENode k_node = mk_var(k_id);
        ENode lhs = mk_app(sb_id, {k_node, t, expr});

        if (expr.is_var && expr.id == k_id) {
            if (!sb_var_s) throw CompileError("spec missing sb_var for induction", loc);
            emit_apply_stmt(*sb_var_s, {k_node, t});
            return t;
        }
        if (!contains_var(expr, k_id)) {
            if (!sb_const_s) throw CompileError("spec missing sb_const for induction", loc);
            emit_apply_stmt(*sb_const_s, {k_node, t, expr});
            return expr;
        }
        uint32_t succ_id = UINT32_MAX, add_id = UINT32_MAX, mul_id = UINT32_MAX;
        match_term_id("succ", succ_id);
        match_term_id("add", add_id);
        match_term_id("mul", mul_id);

        if (expr.id == succ_id && expr.args.size() == 1 && sb_succ_s) {
            emit_apply_stmt(*sb_succ_s, {k_node, t, expr.args[0]});
            ENode r0 = emit_sb_reduce(sb_nm, t, k_id, expr.args[0], loc);
            const StmtInfo* cg = find_cong_for(succ_id, 1);
            if (!cg) throw CompileError("spec missing eq_cong_succ for induction", loc);
            emit_apply_stmt(*cg, {mk_app(sb_id, {k_node, t, expr.args[0]}), r0});
            ENode res = mk_app(succ_id, {r0});
            emit_apply_stmt(*eq_trans_, {lhs, mk_app(succ_id, {mk_app(sb_id, {k_node, t, expr.args[0]})}), res});
            return res;
        }
        if (expr.id == add_id && expr.args.size() == 2 && sb_add_s) {
            emit_apply_stmt(*sb_add_s, {k_node, t, expr.args[0], expr.args[1]});
            ENode r0 = emit_sb_reduce(sb_nm, t, k_id, expr.args[0], loc);
            ENode r1 = emit_sb_reduce(sb_nm, t, k_id, expr.args[1], loc);
            ENode s0 = mk_app(sb_id, {k_node, t, expr.args[0]});
            ENode s1 = mk_app(sb_id, {k_node, t, expr.args[1]});
            const StmtInfo* cg = find_cong_for(add_id, 2);
            if (!cg) throw CompileError("spec missing eq_cong_add for induction", loc);
            emit_apply_stmt(*cg, {s0, r0, s1, r1});
            ENode res = mk_app(add_id, {r0, r1});
            emit_apply_stmt(*eq_trans_, {lhs, mk_app(add_id, {s0, s1}), res});
            return res;
        }
        if (expr.id == mul_id && expr.args.size() == 2 && sb_mul_s) {
            emit_apply_stmt(*sb_mul_s, {k_node, t, expr.args[0], expr.args[1]});
            ENode r0 = emit_sb_reduce(sb_nm, t, k_id, expr.args[0], loc);
            ENode r1 = emit_sb_reduce(sb_nm, t, k_id, expr.args[1], loc);
            ENode s0 = mk_app(sb_id, {k_node, t, expr.args[0]});
            ENode s1 = mk_app(sb_id, {k_node, t, expr.args[1]});
            const StmtInfo* cg = find_cong_for(mul_id, 2);
            if (!cg) throw CompileError("spec missing eq_cong_mul for induction", loc);
            emit_apply_stmt(*cg, {s0, r0, s1, r1});
            ENode res = mk_app(mul_id, {r0, r1});
            emit_apply_stmt(*eq_trans_, {lhs, mk_app(mul_id, {s0, s1}), res});
            return res;
        }
        if (sb_op_s && expr.args.size() == 2 && !sb_op_s->concl.is_var &&
            sb_op_s->concl.args[0].args.size() == 3 && sb_op_s->concl.args[0].args[2].id == expr.id) {
            emit_apply_stmt(*sb_op_s, {k_node, t, expr.args[0], expr.args[1]});
            ENode r0 = emit_sb_reduce(sb_nm, t, k_id, expr.args[0], loc);
            ENode r1 = emit_sb_reduce(sb_nm, t, k_id, expr.args[1], loc);
            ENode s0 = mk_app(sb_id, {k_node, t, expr.args[0]});
            ENode s1 = mk_app(sb_id, {k_node, t, expr.args[1]});
            const StmtInfo* cg = find_cong_for(expr.id, 2);
            if (!cg) throw CompileError("spec missing congruence rule for binary op in sb reduction", loc);
            emit_apply_stmt(*cg, {s0, r0, s1, r1});
            ENode res = mk_app(expr.id, {r0, r1});
            emit_apply_stmt(*eq_trans_, {lhs, mk_app(expr.id, {s0, s1}), res});
            return res;
        }
        throw CompileError("cannot reduce substitution " + show_enode(lhs) + " with available sb_* axioms", loc);
    }

    // Wrap a constant proof of `q` into `ih_eq ==> q` using ax_k + ax_mp
    void lift_const_to_imp(const ENode& ih_eq, const ENode& q, SrcLoc loc) {
        const StmtInfo* ax_k = find_stmt("ax_k");
        const StmtInfo* ax_mp = find_stmt("ax_mp");
        if (!ax_k || !ax_mp) throw CompileError("induction requires ax_k and ax_mp in spec", loc);
        emit_apply_stmt(*ax_k, {q, ih_eq});
        emit_apply_stmt(*ax_mp, {q, mk_app(cs_.term_idx.at("imp"), {ih_eq, q})});
    }

    // Chain `ih_eq ==> (a = b)` (below on stack) and `ih_eq ==> (b = c)` (top of stack) -> `ih_eq ==> (a = c)`
    void chain_eq_imp(const ENode& ih_eq, const ENode& a, const ENode& b, const ENode& c, SrcLoc loc) {
        const StmtInfo* ax_mp = find_stmt("ax_mp");
        const StmtInfo* ax_s = find_stmt("ax_s");
        const StmtInfo* imp_trans_s = find_stmt("imp_trans");
        const StmtInfo* eq_imp_trans_s = find_stmt("eq_imp_trans");
        if (!ax_mp || !ax_s || !imp_trans_s || !eq_imp_trans_s)
            throw CompileError("induction requires ax_mp, ax_s, imp_trans, eq_imp_trans in spec", loc);
        uint32_t imp_id = cs_.term_idx.at("imp");
        ENode ab = mk_app(eq_term_idx_, {a, b});
        ENode bc = mk_app(eq_term_idx_, {b, c});
        ENode ac = mk_app(eq_term_idx_, {a, c});
        ENode bc_ac = mk_app(imp_id, {bc, ac});
        uint32_t s_h2 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        // top is now h1: ih_eq ==> (a = b)
        emit_apply_stmt(*eq_imp_trans_s, {a, b, c});
        emit_apply_stmt(*imp_trans_s, {ih_eq, ab, bc_ac});
        // top is now: ih_eq ==> ((b = c) ==> (a = c))
        emit_raw_uvar(OP_LOAD_PROOF, s_h2);
        emit_apply_stmt(*ax_s, {ih_eq, bc, ac});
        // ax_s pushes (ih ==> (bc ==> ac)) ==> ((ih ==> bc) ==> (ih ==> ac))
        uint32_t s_ax = next_proof_slot_++; emit_raw(OP_STORE_PROOF); // s_ax
        uint32_t s_l2 = next_proof_slot_++; emit_raw(OP_STORE_PROOF); // h2
        // top is: ih ==> (bc ==> ac)
        emit_raw_uvar(OP_LOAD_PROOF, s_ax);
        emit_apply_stmt(*ax_mp, {mk_app(imp_id, {ih_eq, bc_ac}), mk_app(imp_id, {mk_app(imp_id, {ih_eq, bc}), mk_app(imp_id, {ih_eq, ac})})});
        // top is: (ih ==> bc) ==> (ih ==> ac); swap h2 below it
        uint32_t s_fn = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_l2);
        emit_raw_uvar(OP_LOAD_PROOF, s_fn);
        emit_apply_stmt(*ax_mp, {mk_app(imp_id, {ih_eq, bc}), mk_app(imp_id, {ih_eq, ac})});
    }

    // Lift a proof step `L = R` under hypothesis `ih_name: ih_eq` to emit `ih_eq ==> (L = R)`
    void prove_eq_imp_tactic(const ENode& ih_eq, const std::string& ih_name, const ENode& L, const ENode& R,
                             const std::vector<TacticPtr>& tacs, SrcLoc loc) {
        const StmtInfo* imp_self_s = find_stmt("imp_self");
        const StmtInfo* imp_trans_s = find_stmt("imp_trans");
        const StmtInfo* eq_imp_succ_s = find_stmt("eq_imp_succ");
        const StmtInfo* eq_imp_add_l_s = find_stmt("eq_imp_add_l");
        const StmtInfo* eq_imp_add_r_s = find_stmt("eq_imp_add_r");
        if (!imp_self_s || !imp_trans_s)
            throw CompileError("induction requires imp_self and imp_trans in spec", loc);

        if (tacs.size() == 1 && tacs[0]->kind == TacticStep::Calc) {
            const auto& steps = tacs[0]->calc_steps;
            ENode cur_l = lower_expr(steps[0].lhs, var_env_);
            ENode prev_r = cur_l;
            for (size_t i = 0; i < steps.size(); i++) {
                ENode sl = (i == 0) ? cur_l : prev_r;
                ENode sr = lower_expr(steps[i].rhs, var_env_);
                prove_eq_imp_tactic(ih_eq, ih_name, sl, sr, steps[i].tactic, steps[i].loc);
                if (i > 0) chain_eq_imp(ih_eq, cur_l, prev_r, sr, steps[i].loc);
                prev_r = sr;
            }
            if (cur_l != L || prev_r != R)
                throw CompileError("induction step calc bounds mismatch", loc);
            return;
        }
        ENode eq_lr = mk_app(eq_term_idx_, {L, R});
        bool uses_ih = false;
        for (const auto& t : tacs) {
            if ((t->kind == TacticStep::Rw || t->kind == TacticStep::Exact || t->kind == TacticStep::Apply) &&
                t->name == ih_name) uses_ih = true;
            if (t->kind == TacticStep::Exact && t->expr && t->expr->kind == FormalExpr::Var && t->expr->name == ih_name)
                uses_ih = true;
        }
        if (!uses_ih) {
            prove_goal_with_tactics(eq_lr, tacs);
            lift_const_to_imp(ih_eq, eq_lr, loc);
            return;
        }
        if (tacs.size() == 1 && tacs[0]->reverse)
            throw CompileError("rw <- on induction hypothesis is not supported; orient the theorem equality directly", loc);

        // Recursive congruence lifting over ih_eq
        std::function<bool(const ENode&, const ENode&)> lift_ih = [&](const ENode& a, const ENode& b) -> bool {
            if (a == ih_eq.args[0] && b == ih_eq.args[1]) {
                emit_apply_stmt(*imp_self_s, {ih_eq});
                return true;
            }
            uint32_t succ_id = UINT32_MAX, add_id = UINT32_MAX;
            match_term_id("succ", succ_id);
            match_term_id("add", add_id);
            if (!a.is_var && !b.is_var && a.id == succ_id && b.id == succ_id && eq_imp_succ_s) {
                if (lift_ih(a.args[0], b.args[0])) {
                    emit_apply_stmt(*eq_imp_succ_s, {a.args[0], b.args[0]});
                    emit_apply_stmt(*imp_trans_s, {ih_eq, mk_app(eq_term_idx_, {a.args[0], b.args[0]}), mk_app(eq_term_idx_, {a, b})});
                    return true;
                }
            }
            if (!a.is_var && !b.is_var && a.id == add_id && b.id == add_id) {
                if (a.args[1] == b.args[1] && eq_imp_add_l_s) {
                    if (lift_ih(a.args[0], b.args[0])) {
                        emit_apply_stmt(*eq_imp_add_l_s, {a.args[0], b.args[0], a.args[1]});
                        emit_apply_stmt(*imp_trans_s, {ih_eq, mk_app(eq_term_idx_, {a.args[0], b.args[0]}), mk_app(eq_term_idx_, {a, b})});
                        return true;
                    }
                }
                if (a.args[0] == b.args[0] && eq_imp_add_r_s) {
                    if (lift_ih(a.args[1], b.args[1])) {
                        emit_apply_stmt(*eq_imp_add_r_s, {a.args[0], a.args[1], b.args[1]});
                        emit_apply_stmt(*imp_trans_s, {ih_eq, mk_app(eq_term_idx_, {a.args[1], b.args[1]}), mk_app(eq_term_idx_, {a, b})});
                        return true;
                    }
                }
            }
            return false;
        };
        if (!lift_ih(L, R))
            throw CompileError("induction step could not lift '" + ih_name + "' across " + show_enode(L) + " = " + show_enode(R), loc);
    }

    void prove_induction(const ENode& goal, const std::string& var_name,
                         const std::vector<std::string>& dummies,
                         const std::vector<TacticPtr>& base_tacs,
                         const std::vector<TacticPtr>& step_tacs, SrcLoc loc,
                         std::vector<SpineNode>* out_spine = nullptr, int depth = 0) {
        const StmtInfo* ind = find_stmt("nat_ind_eq");
        if (!ind || !eq_refl_ || !eq_symm_ || !eq_trans_)
            throw CompileError("induction requires nat_ind_eq, eq_refl, eq_symm, eq_trans in spec", loc);
        auto vit = var_env_.find(var_name);
        if (vit == var_env_.end()) throw CompileError("unknown induction variable '" + var_name + "'", loc);
        uint32_t v_id = vit->second;
        if (dummies.size() < 2) throw CompileError("induction requires step variable and ih name", loc);
        std::string k_name = dummies[0], ih_name = dummies[1];
        if (var_env_.count(k_name) && !local_is_bound_[var_env_[k_name]])
            throw CompileError("induction step variable '" + k_name + "' shadows an existing theorem variable", loc);

        uint32_t zero_id = cs_.term_idx.at("zero"), succ_id = cs_.term_idx.at("succ");
        ENode z = mk_app(zero_id, {});
        uint32_t k_id = alloc_dummy("Nat", k_name);
        ENode k_node = mk_var(k_id);
        ENode sk_node = mk_app(succ_id, {k_node});

        ENode lhs_k = replace_var_enode(goal.args[0], v_id, k_id);
        ENode rhs_k = replace_var_enode(goal.args[1], v_id, k_id);
        ENode ih_eq = mk_app(eq_term_idx_, {lhs_k, rhs_k});

        // 1. Base case: sb_nat(k, 0, lhs_k) = sb_nat(k, 0, rhs_k)
        uint32_t sb_id = cs_.term_idx.at("sb_nat");
        ENode bl_sub = replace_var_with_expr(lhs_k, k_id, z);
        ENode br_sub = replace_var_with_expr(rhs_k, k_id, z);
        ENode bl_sb = mk_app(sb_id, {k_node, z, lhs_k});
        ENode br_sb = mk_app(sb_id, {k_node, z, rhs_k});
        emit_sb_reduce("sb_nat", z, k_id, lhs_k, loc);
        if (out_spine) {
            SpineNode bn; bn.kind = "branch"; bn.name = "base"; bn.statement = show_enode(mk_app(eq_term_idx_, {bl_sub, br_sub}));
            bn.tactic = summarize_tactics(base_tacs); bn.line = loc.line; bn.depth = depth; bn.ir_start = ir_.size();
            prove_goal_with_tactics(mk_app(eq_term_idx_, {bl_sub, br_sub}), base_tacs, &bn.children, depth + 1);
            bn.ir_end = ir_.size(); out_spine->push_back(std::move(bn));
        } else {
            prove_goal_with_tactics(mk_app(eq_term_idx_, {bl_sub, br_sub}), base_tacs);
        }
        emit_apply_stmt(*eq_trans_, {bl_sb, bl_sub, br_sub});
        emit_sb_reduce("sb_nat", z, k_id, rhs_k, loc);
        emit_apply_stmt(*eq_symm_, {br_sb, br_sub});
        emit_apply_stmt(*eq_trans_, {bl_sb, br_sub, br_sb});
        // Proof stack now has [h0]

        // 2. Step case: (lhs_k = rhs_k) ==> (sb_nat(k, succ(k), lhs_k) = sb_nat(k, succ(k), rhs_k))
        ENode sl_sub = replace_var_with_expr(lhs_k, k_id, sk_node);
        ENode sr_sub = replace_var_with_expr(rhs_k, k_id, sk_node);
        ENode sl_sb = mk_app(sb_id, {k_node, sk_node, lhs_k});
        ENode sr_sb = mk_app(sb_id, {k_node, sk_node, rhs_k});
        emit_sb_reduce("sb_nat", sk_node, k_id, lhs_k, loc);
        lift_const_to_imp(ih_eq, mk_app(eq_term_idx_, {sl_sb, sl_sub}), loc);
        if (out_spine) {
            SpineNode stn; stn.kind = "branch"; stn.name = "step " + k_name + " " + ih_name;
            stn.statement = show_enode(mk_app(eq_term_idx_, {sl_sub, sr_sub}));
            stn.tactic = summarize_tactics(step_tacs); stn.line = loc.line; stn.depth = depth; stn.ir_start = ir_.size();
            prove_eq_imp_tactic(ih_eq, ih_name, sl_sub, sr_sub, step_tacs, loc);
            stn.ir_end = ir_.size(); out_spine->push_back(std::move(stn));
        } else {
            prove_eq_imp_tactic(ih_eq, ih_name, sl_sub, sr_sub, step_tacs, loc);
        }
        chain_eq_imp(ih_eq, sl_sb, sl_sub, sr_sub, loc);
        emit_sb_reduce("sb_nat", sk_node, k_id, rhs_k, loc);
        emit_apply_stmt(*eq_symm_, {sr_sb, sr_sub});
        lift_const_to_imp(ih_eq, mk_app(eq_term_idx_, {sr_sub, sr_sb}), loc);
        chain_eq_imp(ih_eq, sl_sb, sr_sub, sr_sb, loc);
        // Proof stack now has [h0, hs]

        // 3. Apply nat_ind_eq(k, lhs_k, rhs_k, n) using h0, hs
        emit_apply_stmt(*ind, {k_node, lhs_k, rhs_k, mk_var(v_id)});

        // 4. Reduce sb_nat(k, n, lhs_k) = goal.args[0] and rhs
        ENode nl_sb = mk_app(sb_id, {k_node, mk_var(v_id), lhs_k});
        ENode nr_sb = mk_app(sb_id, {k_node, mk_var(v_id), rhs_k});
        uint32_t s_ind = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_sb_reduce("sb_nat", mk_var(v_id), k_id, lhs_k, loc);
        emit_apply_stmt(*eq_symm_, {nl_sb, goal.args[0]});
        emit_raw_uvar(OP_LOAD_PROOF, s_ind);
        emit_apply_stmt(*eq_trans_, {goal.args[0], nl_sb, nr_sb});
        emit_sb_reduce("sb_nat", mk_var(v_id), k_id, rhs_k, loc);
        emit_apply_stmt(*eq_trans_, {goal.args[0], nr_sb, goal.args[1]});
    }

    // Certified finite-model decision procedure (emits explicit table lookups & quantifier checks into MPB1!)
    void prove_decide_finite(const ENode& goal, SrcLoc loc) {
        std::vector<ENode> carrier;
        for (const auto& t : spec_.terms) {
            if (t.params.empty() && t.ret_sort == "E") {
                carrier.push_back(mk_app(cs_.term_idx.at(t.name), {}));
            }
        }
        if (carrier.empty()) throw CompileError("decide_finite requires finite carrier constants of sort E", loc);

        auto is_const = [&](const ENode& n) -> bool {
            return std::find(carrier.begin(), carrier.end(), n) != carrier.end();
        };
        auto find_table_eq = [&](uint32_t op_id, const ENode& a, const ENode& b, ENode& out_val) -> const StmtInfo* {
            for (const auto& [nm, st] : stmts_) {
                if (!st.hyps.empty() || !st.binders.empty()) continue;
                if (st.concl.is_var || st.concl.id != eq_term_idx_) continue;
                const ENode& l = st.concl.args[0];
                if (!l.is_var && l.id == op_id && l.args.size() == 2 && l.args[0] == a && l.args[1] == b) {
                    out_val = st.concl.args[1];
                    return &st;
                }
            }
            return nullptr;
        };
        auto find_neq = [&](const ENode& a, const ENode& b) -> const StmtInfo* {
            uint32_t neg_id = cs_.term_idx.at("neg");
            for (const auto& [nm, st] : stmts_) {
                if (!st.hyps.empty() || !st.binders.empty()) continue;
                if (!st.concl.is_var && st.concl.id == neg_id && st.concl.args.size() == 1 &&
                    !st.concl.args[0].is_var && st.concl.args[0].id == eq_term_idx_ &&
                    st.concl.args[0].args[0] == a && st.concl.args[0].args[1] == b) {
                    return &st;
                }
            }
            return nullptr;
        };

        std::function<ENode(const ENode&)> eval_emit = [&](const ENode& e) -> ENode {
            if (is_const(e)) { emit_apply_stmt(*eq_refl_, {e}); return e; }
            if (!e.is_var && e.args.size() == 2) {
                ENode v0 = eval_emit(e.args[0]);
                ENode v1 = eval_emit(e.args[1]);
                const StmtInfo* cg = find_cong_for(e.id, 2);
                if (!cg) throw CompileError("decide_finite missing congruence rule for " + term_name_[e.id], loc);
                emit_apply_stmt(*cg, {e.args[0], v0, e.args[1], v1});
                ENode res;
                const StmtInfo* tbl = find_table_eq(e.id, v0, v1, res);
                if (!tbl) throw CompileError("decide_finite missing table entry for " + show_enode(mk_app(e.id, {v0, v1})), loc);
                emit_apply_stmt(*tbl, {});
                emit_apply_stmt(*eq_trans_, {e, mk_app(e.id, {v0, v1}), res});
                return res;
            }
            throw CompileError("decide_finite cannot evaluate term " + show_enode(e), loc);
        };

        auto eval_pure = [&](const auto& self, const ENode& e) -> ENode {
            if (is_const(e)) return e;
            ENode v0 = self(self, e.args[0]), v1 = self(self, e.args[1]);
            ENode res;
            if (!find_table_eq(e.id, v0, v1, res)) throw CompileError("missing table entry in decide_finite", loc);
            return res;
        };

        uint32_t conj_id = cs_.term_idx.count("conj") ? cs_.term_idx.at("conj") : UINT32_MAX;
        uint32_t neg_id = cs_.term_idx.count("neg") ? cs_.term_idx.at("neg") : UINT32_MAX;
        uint32_t fa_id = cs_.term_idx.count("forall_e") ? cs_.term_idx.at("forall_e") : UINT32_MAX;
        uint32_t ex_id = cs_.term_idx.count("exists_e") ? cs_.term_idx.at("exists_e") : UINT32_MAX;
        uint32_t sb_e_id = cs_.term_idx.count("sb_e") ? cs_.term_idx.at("sb_e") : UINT32_MAX;
        uint32_t sb_p_id = cs_.term_idx.count("sb_prop") ? cs_.term_idx.at("sb_prop") : UINT32_MAX;
        const StmtInfo* and_i = find_stmt("and_intro");
        const StmtInfo* fa_i = find_stmt("forall_e_intro");
        const StmtInfo* ex_i = find_stmt("ex_intro");
        const StmtInfo* not_fa_i = find_stmt("not_forall_e");
        const StmtInfo* sb_eq_i = find_stmt("sb_eq_intro");
        const StmtInfo* sb_neg_i = find_stmt("sb_neg_intro");
        const StmtInfo* sb_fa_i = find_stmt("sb_forall_intro");
        const StmtInfo* sb_ex_i = find_stmt("sb_exists_intro");
        const StmtInfo* neq_cast = find_stmt("neq_cast");

        std::function<bool(const ENode&)> check_bool = [&](const ENode& f) -> bool {
            if (!f.is_var && f.id == eq_term_idx_) return eval_pure(eval_pure, f.args[0]) == eval_pure(eval_pure, f.args[1]);
            if (!f.is_var && f.id == neg_id) return !check_bool(f.args[0]);
            if (!f.is_var && f.id == conj_id) return check_bool(f.args[0]) && check_bool(f.args[1]);
            if (!f.is_var && f.id == fa_id) {
                for (const auto& c : carrier) if (!check_bool(replace_var_with_expr(f.args[1], f.args[0].id, c))) return false;
                return true;
            }
            if (!f.is_var && f.id == ex_id) {
                for (const auto& c : carrier) if (check_bool(replace_var_with_expr(f.args[1], f.args[0].id, c))) return true;
                return false;
            }
            return false;
        };

        std::function<void(const ENode&, const ENode&, const ENode&)> emit_sb_prop = [&](const ENode& t, const ENode& x_var, const ENode& p) {
            if (!p.is_var && p.id == eq_term_idx_ && sb_eq_i) {
                emit_sb_reduce("sb_e", t, x_var.id, p.args[0], loc);
                ENode lv = eval_emit(replace_var_with_expr(p.args[0], x_var.id, t));
                emit_apply_stmt(*eq_trans_, {mk_app(sb_e_id, {x_var, t, p.args[0]}), replace_var_with_expr(p.args[0], x_var.id, t), lv});
                emit_sb_reduce("sb_e", t, x_var.id, p.args[1], loc);
                ENode rv = eval_emit(replace_var_with_expr(p.args[1], x_var.id, t));
                emit_apply_stmt(*eq_trans_, {mk_app(sb_e_id, {x_var, t, p.args[1]}), replace_var_with_expr(p.args[1], x_var.id, t), rv});
                if (lv != rv) throw CompileError("decide_finite refuted equality in sb_prop", loc);
                emit_apply_stmt(*eq_symm_, {mk_app(sb_e_id, {x_var, t, p.args[1]}), rv});
                emit_apply_stmt(*eq_trans_, {mk_app(sb_e_id, {x_var, t, p.args[0]}), lv, mk_app(sb_e_id, {x_var, t, p.args[1]})});
                emit_apply_stmt(*sb_eq_i, {x_var, t, p.args[0], p.args[1]});
                return;
            }
            if (!p.is_var && p.id == neg_id && !p.args[0].is_var && p.args[0].id == eq_term_idx_ && sb_neg_i && neq_cast) {
                const ENode& eqp = p.args[0];
                ENode lv_e = emit_sb_reduce("sb_e", t, x_var.id, eqp.args[0], loc);
                ENode lv = eval_emit(lv_e);
                emit_apply_stmt(*eq_trans_, {mk_app(sb_e_id, {x_var, t, eqp.args[0]}), lv_e, lv});
                ENode rv_e = emit_sb_reduce("sb_e", t, x_var.id, eqp.args[1], loc);
                ENode rv = eval_emit(rv_e);
                emit_apply_stmt(*eq_trans_, {mk_app(sb_e_id, {x_var, t, eqp.args[1]}), rv_e, rv});
                const StmtInfo* nq = find_neq(lv, rv);
                if (!nq) throw CompileError("decide_finite missing neq axiom for " + show_enode(lv) + " != " + show_enode(rv), loc);
                emit_apply_stmt(*nq, {});
                emit_apply_stmt(*neq_cast, {mk_app(sb_e_id, {x_var, t, eqp.args[0]}), lv, mk_app(sb_e_id, {x_var, t, eqp.args[1]}), rv});
                emit_apply_stmt(*sb_neg_i, {x_var, t, eqp.args[0], eqp.args[1]});
                return;
            }
            if (!p.is_var && p.id == fa_id && sb_fa_i) {
                // Subst inside forall y, body (where y != x)
                for (const auto& c : carrier) {
                    emit_sb_prop(c, p.args[0], replace_var_with_expr(p.args[1], x_var.id, t));
                }
                emit_apply_stmt(*fa_i, {p.args[0], replace_var_with_expr(p.args[1], x_var.id, t)});
                emit_apply_stmt(*sb_fa_i, {x_var, t, p.args[0], p.args[1]});
                return;
            }
            if (!p.is_var && p.id == ex_id && sb_ex_i) {
                ENode body_sub = replace_var_with_expr(p.args[1], x_var.id, t);
                for (const auto& c : carrier) {
                    if (check_bool(replace_var_with_expr(body_sub, p.args[0].id, c))) {
                        emit_sb_prop(c, p.args[0], body_sub);
                        emit_apply_stmt(*ex_i, {p.args[0], body_sub, c});
                        emit_apply_stmt(*sb_ex_i, {x_var, t, p.args[0], p.args[1]});
                        return;
                    }
                }
                throw CompileError("decide_finite found no witness for nested exists", loc);
            }
            throw CompileError("decide_finite unsupported sb_prop body: " + show_enode(p), loc);
        };

        std::function<void(const ENode&)> prove_f = [&](const ENode& f) {
            if (!f.is_var && f.id == conj_id && and_i) {
                prove_f(f.args[0]);
                prove_f(f.args[1]);
                emit_apply_stmt(*and_i, {f.args[0], f.args[1]});
                return;
            }
            if (!f.is_var && f.id == eq_term_idx_) {
                ENode lv = eval_emit(f.args[0]);
                ENode rv = eval_emit(f.args[1]);
                if (lv != rv) throw CompileError("decide_finite refuted equality: " + show_enode(lv) + " != " + show_enode(rv), loc);
                emit_apply_stmt(*eq_symm_, {f.args[1], rv});
                emit_apply_stmt(*eq_trans_, {f.args[0], lv, f.args[1]});
                return;
            }
            if (!f.is_var && f.id == neg_id && !f.args[0].is_var && f.args[0].id == eq_term_idx_ && neq_cast) {
                ENode lv = eval_pure(eval_pure, f.args[0].args[0]);
                ENode rv = eval_pure(eval_pure, f.args[0].args[1]);
                const StmtInfo* nq = find_neq(lv, rv);
                if (!nq) throw CompileError("decide_finite cannot refute " + show_enode(f.args[0]), loc);
                // neq_cast hypothesis order: [h: neg(lv = rv)] [h1: a = lv] [h2: c = rv]
                emit_apply_stmt(*nq, {});
                eval_emit(f.args[0].args[0]);
                eval_emit(f.args[0].args[1]);
                emit_apply_stmt(*neq_cast, {f.args[0].args[0], lv, f.args[0].args[1], rv});
                return;
            }
            // Match any finite-carrier quantifier intro / refutation schema in spec directly
            // (e.g. fa1_rp_lid, fa2_nand_comm, fa3_lp_assoc, nfa_rp_comm, nfa_nand_assoc, ...)
            for (const auto& [nm, st] : stmts_) {
                if (!st.is_axiom || st.hyps.empty()) continue;
                std::map<uint32_t, ENode> env;
                if (!match_enode(st.concl, f, env)) continue;
                std::vector<ENode> sub;
                bool ok_b = true;
                for (size_t i = 0; i < st.binders.size(); i++) {
                    if (!env.count(uint32_t(i))) { ok_b = false; break; }
                    sub.push_back(env[uint32_t(i)]);
                }
                if (!ok_b) continue;
                // Recursively certify every ground table hypothesis before applying schema!
                for (const auto& h : st.hyps) prove_f(subst_enode(h, sub));
                emit_apply_stmt(st, sub);
                return;
            }
            if (!f.is_var && f.id == neg_id && !f.args[0].is_var && f.args[0].id == fa_id && not_fa_i && ex_i) {
                ENode xv = f.args[0].args[0];
                ENode body = f.args[0].args[1];
                ENode nbody = mk_app(neg_id, {body});
                for (const auto& c : carrier) {
                    if (check_bool(mk_app(neg_id, {replace_var_with_expr(body, xv.id, c)}))) {
                        emit_sb_prop(c, xv, nbody);
                        emit_apply_stmt(*ex_i, {xv, nbody, c});
                        emit_apply_stmt(*not_fa_i, {xv, body});
                        return;
                    }
                }
                throw CompileError("decide_finite found no counterexample refuting " + show_enode(f.args[0]), loc);
            }
            if (!f.is_var && f.id == fa_id && fa_i) {
                for (const auto& c : carrier) emit_sb_prop(c, f.args[0], f.args[1]);
                emit_apply_stmt(*fa_i, {f.args[0], f.args[1]});
                return;
            }
            if (!f.is_var && f.id == ex_id && ex_i) {
                for (const auto& c : carrier) {
                    if (check_bool(replace_var_with_expr(f.args[1], f.args[0].id, c))) {
                        emit_sb_prop(c, f.args[0], f.args[1]);
                        emit_apply_stmt(*ex_i, {f.args[0], f.args[1], c});
                        return;
                    }
                }
                throw CompileError("decide_finite found no witness for " + show_enode(f), loc);
            }
            throw CompileError("decide_finite unsupported formula: " + show_enode(f), loc);
        };
        (void)sb_p_id;
        prove_f(goal);
    }

    // =========================================================================
    // LAYER 1 PROOF FACTORY: `ring`, `nat_ring`, `ac_refl`
    // Emits ONLY primitive axiom applications + canonical MPB1 opcodes!
    // Zero Layer 0 changes - verified byte-for-byte by libmathv-c & libmathv-rs.
    // =========================================================================
    struct RingCfg {
        bool has_ring = false; // neg + sub present
        uint32_t zero_id = UINT32_MAX, succ_id = UINT32_MAX;
        uint32_t add_id = UINT32_MAX, mul_id = UINT32_MAX;
        uint32_t pow_id = UINT32_MAX, sub_id = UINT32_MAX, neg_id = UINT32_MAX;
        const StmtInfo *cg_add = nullptr, *cg_mul = nullptr, *cg_succ = nullptr;
        const StmtInfo *cg_pow = nullptr, *cg_sub = nullptr, *cg_neg = nullptr;
        const StmtInfo *add_zero = nullptr, *zero_add = nullptr, *add_succ = nullptr, *succ_eq = nullptr, *add_10 = nullptr;
        const StmtInfo *add_comm = nullptr, *add_assoc = nullptr;
        const StmtInfo *mul_zero = nullptr, *zero_mul = nullptr, *mul_succ = nullptr;
        const StmtInfo *mul_one = nullptr, *one_mul = nullptr;
        const StmtInfo *mul_comm = nullptr, *mul_assoc = nullptr;
        const StmtInfo *mul_add_l = nullptr, *mul_add_r = nullptr;
        const StmtInfo *pow_zero = nullptr, *pow_succ = nullptr;
        const StmtInfo *sub_def = nullptr, *add_neg_r = nullptr, *add_neg_l = nullptr, *neg_neg = nullptr;
        const StmtInfo *mul_neg_r = nullptr, *mul_neg_l = nullptr, *neg_mul_neg = nullptr;
    };

    struct PolyTerm {
        std::vector<ENode> vars; // sorted ascending by ENode::operator<
        int64_t coeff = 0;       // strictly != 0
    };
    using Poly = std::vector<PolyTerm>; // strictly sorted ascending by vars

    static bool vars_less(const std::vector<ENode>& a, const std::vector<ENode>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    }

    bool match_term_id(const std::string& nm, uint32_t& out) const {
        auto it = cs_.term_idx.find(nm);
        if (it == cs_.term_idx.end()) return false;
        out = it->second; return true;
    }

    RingCfg detect_ring_cfg(SrcLoc loc) const {
        RingCfg c;
        if (!eq_refl_ || !eq_symm_ || !eq_trans_)
            throw CompileError("ring/nat_ring requires eq_refl, eq_symm, eq_trans in spec", loc);
        match_term_id("zero", c.zero_id);
        match_term_id("succ", c.succ_id);
        match_term_id("add", c.add_id);
        match_term_id("mul", c.mul_id);
        match_term_id("pow", c.pow_id);
        match_term_id("sub", c.sub_id);
        match_term_id("neg", c.neg_id);
        if (c.zero_id == UINT32_MAX || c.succ_id == UINT32_MAX ||
            c.add_id == UINT32_MAX || c.mul_id == UINT32_MAX) {
            throw CompileError("ring/nat_ring requires zero, succ, add, mul in spec", loc);
        }
        ENode z = mk_app(c.zero_id, {});
        ENode one = mk_app(c.succ_id, {z});
        ENode v0 = mk_var(0), v1 = mk_var(1), v2 = mk_var(2);
        auto bin = [&](uint32_t id, const ENode& a, const ENode& b) { return mk_app(id, {a, b}); };
        auto un  = [&](uint32_t id, const ENode& a) { return mk_app(id, {a}); };

        uint32_t tgt_idx = cs_.stmt_idx.at(target_name_);
        auto usable = [&](const StmtInfo& s) { return s.is_axiom || s.spec_idx < tgt_idx; };
        auto mk_nat_c = [&](int64_t k) {
            ENode cur = z;
            for (int64_t i = 0; i < k; i++) cur = un(c.succ_id, cur);
            return cur;
        };
        ENode ten = mk_nat_c(10);
        for (const auto* cg : eq_congs_) {
            if (!usable(*cg)) continue;
            uint32_t hid = cg->concl.args[0].id;
            if (hid == c.add_id) c.cg_add = cg;
            else if (hid == c.mul_id) c.cg_mul = cg;
            else if (hid == c.succ_id) c.cg_succ = cg;
            else if (hid == c.pow_id) c.cg_pow = cg;
            else if (hid == c.sub_id) c.cg_sub = cg;
            else if (hid == c.neg_id) c.cg_neg = cg;
        }
        for (const auto& [nm, st] : stmts_) {
            if (!usable(st) || !st.hyps.empty() || st.concl.is_var || st.concl.id != eq_term_idx_) continue;
            const ENode& L = st.concl.args[0], &R = st.concl.args[1];
            if (st.binders.size() == 1) {
                if (L == bin(c.add_id, v0, z) && R == v0) c.add_zero = &st;
                if (L == bin(c.add_id, z, v0) && R == v0) c.zero_add = &st;
                if (L == un(c.succ_id, v0) && R == bin(c.add_id, v0, one)) c.succ_eq = &st;
                if (L == bin(c.add_id, v0, ten)) {
                    ENode r_exp = v0;
                    for (int k = 0; k < 10; k++) r_exp = un(c.succ_id, r_exp);
                    if (R == r_exp) c.add_10 = &st;
                }
                if (L == bin(c.mul_id, v0, z) && R == z) c.mul_zero = &st;
                if (L == bin(c.mul_id, z, v0) && R == z) c.zero_mul = &st;
                if (L == bin(c.mul_id, v0, one) && R == v0) c.mul_one = &st;
                if (L == bin(c.mul_id, one, v0) && R == v0) c.one_mul = &st;
                if (c.pow_id != UINT32_MAX && L == bin(c.pow_id, v0, z) && R == one) c.pow_zero = &st;
                if (c.neg_id != UINT32_MAX) {
                    if (L == bin(c.add_id, v0, un(c.neg_id, v0)) && R == z) c.add_neg_r = &st;
                    if (L == bin(c.add_id, un(c.neg_id, v0), v0) && R == z) c.add_neg_l = &st;
                    if (L == un(c.neg_id, un(c.neg_id, v0)) && R == v0) c.neg_neg = &st;
                }
            } else if (st.binders.size() == 2) {
                if (L == bin(c.add_id, v0, un(c.succ_id, v1)) && R == un(c.succ_id, bin(c.add_id, v0, v1))) c.add_succ = &st;
                if (L == bin(c.add_id, v0, v1) && R == bin(c.add_id, v1, v0)) c.add_comm = &st;
                if (L == bin(c.mul_id, v0, un(c.succ_id, v1)) && R == bin(c.add_id, bin(c.mul_id, v0, v1), v0)) c.mul_succ = &st;
                if (L == bin(c.mul_id, v0, v1) && R == bin(c.mul_id, v1, v0)) c.mul_comm = &st;
                if (c.pow_id != UINT32_MAX && L == bin(c.pow_id, v0, un(c.succ_id, v1)) && R == bin(c.mul_id, bin(c.pow_id, v0, v1), v0)) c.pow_succ = &st;
                if (c.sub_id != UINT32_MAX && c.neg_id != UINT32_MAX && L == bin(c.sub_id, v0, v1) && R == bin(c.add_id, v0, un(c.neg_id, v1))) c.sub_def = &st;
                if (c.neg_id != UINT32_MAX) {
                    if (L == bin(c.mul_id, v0, un(c.neg_id, v1)) && R == un(c.neg_id, bin(c.mul_id, v0, v1))) c.mul_neg_r = &st;
                    if (L == bin(c.mul_id, un(c.neg_id, v0), v1) && R == un(c.neg_id, bin(c.mul_id, v0, v1))) c.mul_neg_l = &st;
                    if (L == bin(c.mul_id, un(c.neg_id, v0), un(c.neg_id, v1)) && R == bin(c.mul_id, v0, v1)) c.neg_mul_neg = &st;
                }
            } else if (st.binders.size() == 3) {
                if (L == bin(c.add_id, bin(c.add_id, v0, v1), v2) && R == bin(c.add_id, v0, bin(c.add_id, v1, v2))) c.add_assoc = &st;
                if (L == bin(c.mul_id, bin(c.mul_id, v0, v1), v2) && R == bin(c.mul_id, v0, bin(c.mul_id, v1, v2))) c.mul_assoc = &st;
                if (L == bin(c.mul_id, v0, bin(c.add_id, v1, v2)) && R == bin(c.add_id, bin(c.mul_id, v0, v1), bin(c.mul_id, v0, v2))) c.mul_add_l = &st;
                if (L == bin(c.mul_id, bin(c.add_id, v0, v1), v2) && R == bin(c.add_id, bin(c.mul_id, v0, v2), bin(c.mul_id, v1, v2))) c.mul_add_r = &st;
            }
        }
        c.has_ring = (c.neg_id != UINT32_MAX && c.sub_id != UINT32_MAX && c.add_neg_r && c.sub_def &&
                      c.neg_neg && c.mul_neg_r && c.mul_neg_l && c.neg_mul_neg && c.cg_neg && c.cg_sub);
        if (!c.cg_add || !c.cg_mul || !c.add_zero || !c.add_comm || !c.add_assoc ||
            !c.mul_one || !c.mul_comm || !c.mul_assoc || !c.mul_add_l || !c.mul_add_r) {
            throw CompileError("spec is missing required semiring/ring axioms for ring/nat_ring", loc);
        }
        return c;
    }

    // Proof-building engine emitting directly onto Proof stack via eq_trans / eq_cong_*
    struct RingProver {
        Elaborator& el;
        const RingCfg& c;
        bool use_ring;
        SrcLoc loc;
        ENode z, one;

        RingProver(Elaborator& e, const RingCfg& cfg, bool r, SrcLoc l)
            : el(e), c(cfg), use_ring(r), loc(l),
              z(mk_app(cfg.zero_id, {})), one(mk_app(cfg.succ_id, {mk_app(cfg.zero_id, {})})) {}

        ENode mk_nat(int64_t k) const {
            if (k < 0) return mk_app(c.neg_id, {mk_nat(-k)});
            ENode cur = z;
            for (int64_t i = 0; i < k; i++) cur = mk_app(c.succ_id, {cur});
            return cur;
        }
        ENode mk_add(const ENode& a, const ENode& b) const { return mk_app(c.add_id, {a, b}); }
        ENode mk_mul(const ENode& a, const ENode& b) const { return mk_app(c.mul_id, {a, b}); }
        ENode mk_neg(const ENode& a) const { return mk_app(c.neg_id, {a}); }
        ENode mk_mon(const std::vector<ENode>& vs) const {
            if (vs.empty()) return one;
            ENode cur = vs.back();
            for (size_t i = vs.size() - 1; i > 0; i--) cur = mk_mul(vs[i - 1], cur);
            return cur;
        }
        ENode mk_term_node(const PolyTerm& t) const {
            ENode m = mk_mon(t.vars);
            if (t.vars.empty()) return mk_nat(t.coeff);
            if (t.coeff == 1) return m;
            if (t.coeff == -1) return mk_neg(m);
            if (t.coeff > 0) return mk_mul(mk_nat(t.coeff), m);
            return mk_neg(mk_mul(mk_nat(-t.coeff), m));
        }
        ENode mk_poly_node(const Poly& p) const {
            if (p.empty()) return z;
            ENode cur = mk_term_node(p.back());
            for (size_t i = p.size() - 1; i > 0; i--) cur = mk_add(mk_term_node(p[i - 1]), cur);
            return cur;
        }

        // Stack helpers: each leaves a single proof on the Proof stack!
        void pf_refl(const ENode& a) { el.emit_apply_stmt(*el.eq_refl_, {a}); }
        void pf_symm(const ENode& a, const ENode& b) { el.emit_apply_stmt(*el.eq_symm_, {a, b}); }
        void pf_trans(const ENode& a, const ENode& b, const ENode& d) {
            if (a == b) { /* top has b=d, need to drop? shouldn't call with dup */ }
            el.emit_apply_stmt(*el.eq_trans_, {a, b, d});
        }
        uint32_t save_p() { uint32_t sl = el.next_proof_slot_++; el.emit_raw(OP_STORE_PROOF); return sl; }
        void load_p(uint32_t sl) { el.emit_raw_uvar(OP_LOAD_PROOF, sl); }
        void pf_cong_add(const ENode& a, const ENode& b, const ENode& d, const ENode& e) { el.emit_apply_stmt(*c.cg_add, {a, b, d, e}); }
        void pf_cong_mul(const ENode& a, const ENode& b, const ENode& d, const ENode& e) { el.emit_apply_stmt(*c.cg_mul, {a, b, d, e}); }
        void pf_cong_neg(const ENode& a, const ENode& b) { el.emit_apply_stmt(*c.cg_neg, {a, b}); }
        void pf_cong_succ(const ENode& a, const ENode& b) { el.emit_apply_stmt(*c.cg_succ, {a, b}); }

        void pf_zero_add(const ENode& a) {
            if (c.zero_add) el.emit_apply_stmt(*c.zero_add, {a});
            else { el.emit_apply_stmt(*c.add_comm, {z, a}); el.emit_apply_stmt(*c.add_zero, {a}); pf_trans(mk_add(z, a), mk_add(a, z), a); }
        }
        void pf_one_mul(const ENode& a) {
            if (c.one_mul) el.emit_apply_stmt(*c.one_mul, {a});
            else { el.emit_apply_stmt(*c.mul_comm, {one, a}); el.emit_apply_stmt(*c.mul_one, {a}); pf_trans(mk_mul(one, a), mk_mul(a, one), a); }
        }
        void pf_add_neg_l(const ENode& a) {
            if (c.add_neg_l) el.emit_apply_stmt(*c.add_neg_l, {a});
            else { el.emit_apply_stmt(*c.add_comm, {mk_neg(a), a}); el.emit_apply_stmt(*c.add_neg_r, {a}); pf_trans(mk_add(mk_neg(a), a), mk_add(a, mk_neg(a)), z); }
        }
        void pf_mul_zero(const ENode& a) {
            if (c.mul_zero) { el.emit_apply_stmt(*c.mul_zero, {a}); return; }
            // Pure ring derivation: a*0 = a*0 + 0 = a*0 + (a*0 + -(a*0)) = (a*0+a*0) + -(a*0) = a*(0+0) + -(a*0) = a*0 + -(a*0) = 0
            ENode a0 = mk_mul(a, z), na0 = mk_neg(a0);
            el.emit_apply_stmt(*c.add_zero, {a0}); pf_symm(mk_add(a0, z), a0); // a0 = a0 + 0
            pf_refl(a0); el.emit_apply_stmt(*c.add_neg_r, {a0}); pf_symm(mk_add(a0, na0), z);
            pf_cong_add(a0, a0, z, mk_add(a0, na0));
            pf_trans(a0, mk_add(a0, z), mk_add(a0, mk_add(a0, na0)));
            el.emit_apply_stmt(*c.add_assoc, {a0, a0, na0}); pf_symm(mk_add(mk_add(a0, a0), na0), mk_add(a0, mk_add(a0, na0)));
            pf_trans(a0, mk_add(a0, mk_add(a0, na0)), mk_add(mk_add(a0, a0), na0));
            el.emit_apply_stmt(*c.mul_add_l, {a, z, z}); pf_symm(mk_mul(a, mk_add(z, z)), mk_add(a0, a0));
            pf_refl(na0); pf_cong_add(mk_add(a0, a0), mk_mul(a, mk_add(z, z)), na0, na0);
            pf_trans(a0, mk_add(mk_add(a0, a0), na0), mk_add(mk_mul(a, mk_add(z, z)), na0));
            pf_refl(a); el.emit_apply_stmt(*c.add_zero, {z}); pf_cong_mul(a, a, mk_add(z, z), z);
            pf_refl(na0); pf_cong_add(mk_mul(a, mk_add(z, z)), a0, na0, na0);
            pf_trans(a0, mk_add(mk_mul(a, mk_add(z, z)), na0), mk_add(a0, na0));
            el.emit_apply_stmt(*c.add_neg_r, {a0});
            pf_trans(a0, mk_add(a0, na0), z);
        }
        void pf_zero_mul(const ENode& a) {
            if (c.zero_mul) { el.emit_apply_stmt(*c.zero_mul, {a}); return; }
            el.emit_apply_stmt(*c.mul_comm, {z, a}); pf_mul_zero(a); pf_trans(mk_mul(z, a), mk_mul(a, z), z);
        }
        void pf_succ_eq(const ENode& a) {
            if (c.succ_eq) { el.emit_apply_stmt(*c.succ_eq, {a}); return; }
            // In nat: a + 1 = a + succ(0) = succ(a + 0) = succ(a), then symm
            ENode a1 = mk_add(a, one), s_a0 = mk_app(c.succ_id, {mk_add(a, z)}), sa = mk_app(c.succ_id, {a});
            el.emit_apply_stmt(*c.add_succ, {a, z});
            el.emit_apply_stmt(*c.add_zero, {a}); pf_cong_succ(mk_add(a, z), a);
            pf_trans(a1, s_a0, sa);
            pf_symm(a1, sa);
        }
        void pf_neg_zero() {
            // -0 = 0 + (-0) = 0
            pf_zero_add(mk_neg(z)); pf_symm(mk_add(z, mk_neg(z)), mk_neg(z));
            el.emit_apply_stmt(*c.add_neg_r, {z});
            pf_trans(mk_neg(z), mk_add(z, mk_neg(z)), z);
        }
        void pf_neg_from_mul_neg1(const ENode& a) {
            // (-1) * a = -(1 * a) = -a
            ENode n1 = mk_neg(one), m1a = mk_mul(one, a);
            el.emit_apply_stmt(*c.mul_neg_l, {one, a});
            pf_one_mul(a); pf_cong_neg(m1a, a);
            pf_trans(mk_mul(n1, a), mk_neg(m1a), mk_neg(a));
        }
        void pf_neg_add(const ENode& a, const ENode& b) {
            // -(a+b) = (-1)*(a+b) = (-1)*a + (-1)*b = (-a) + (-b)
            ENode n1 = mk_neg(one), ab = mk_add(a, b);
            pf_neg_from_mul_neg1(ab); pf_symm(mk_mul(n1, ab), mk_neg(ab));
            el.emit_apply_stmt(*c.mul_add_l, {n1, a, b});
            pf_trans(mk_neg(ab), mk_mul(n1, ab), mk_add(mk_mul(n1, a), mk_mul(n1, b)));
            pf_neg_from_mul_neg1(a); pf_neg_from_mul_neg1(b);
            pf_cong_add(mk_mul(n1, a), mk_neg(a), mk_mul(n1, b), mk_neg(b));
            pf_trans(mk_neg(ab), mk_add(mk_mul(n1, a), mk_mul(n1, b)), mk_add(mk_neg(a), mk_neg(b)));
        }

        // Constant arithmetic proofs: mk_nat(a) + mk_nat(b) = mk_nat(a+b), and mul!
        void pf_add_pos(int64_t a, int64_t b) {
            if (b == 0) { el.emit_apply_stmt(*c.add_zero, {mk_nat(a)}); return; }
            if (c.add_10 && a == 0) { pf_zero_add(mk_nat(b)); return; }
            if ((c.add_10 || b > 10) && a < b && c.add_comm) {
                ENode ea = mk_nat(a), eb = mk_nat(b);
                el.emit_apply_stmt(*c.add_comm, {ea, eb});
                pf_add_pos(b, a);
                pf_trans(mk_add(ea, eb), mk_add(eb, ea), mk_nat(a + b));
                return;
            }
            if (b == 1) {
                pf_succ_eq(mk_nat(a)); pf_symm(mk_app(c.succ_id, {mk_nat(a)}), mk_add(mk_nat(a), one));
                return;
            }
            if (b == 10 && c.add_10) {
                el.emit_apply_stmt(*c.add_10, {mk_nat(a)});
                return;
            }
            if (b > 250 && !c.add_10) {
                throw CompileError("nat_ring unary Peano limit exceeded on addition operand " +
                                   std::to_string(b) + " (> 250 without add_10); decompose into base-10 steps or use add_one_eq_succ", loc);
            }
            if (b > 10 && c.add_10 && c.add_assoc) {
                ENode ea = mk_nat(a), eb = mk_nat(b), ebp = mk_nat(b - 10), ten = mk_nat(10);
                ENode eap = mk_nat(a + b - 10), res = mk_nat(a + b);
                pf_refl(ea);
                el.emit_apply_stmt(*c.add_10, {ebp}); pf_symm(mk_add(ebp, ten), eb);
                pf_cong_add(ea, ea, eb, mk_add(ebp, ten));
                el.emit_apply_stmt(*c.add_assoc, {ea, ebp, ten}); pf_symm(mk_add(mk_add(ea, ebp), ten), mk_add(ea, mk_add(ebp, ten)));
                pf_trans(mk_add(ea, eb), mk_add(ea, mk_add(ebp, ten)), mk_add(mk_add(ea, ebp), ten));
                pf_add_pos(a, b - 10); pf_refl(ten); pf_cong_add(mk_add(ea, ebp), eap, ten, ten);
                pf_trans(mk_add(ea, eb), mk_add(mk_add(ea, ebp), ten), mk_add(eap, ten));
                el.emit_apply_stmt(*c.add_10, {eap});
                pf_trans(mk_add(ea, eb), mk_add(eap, ten), res);
                return;
            }
            if (c.add_succ && c.cg_succ) {
                ENode ea = mk_nat(a), eb1 = mk_nat(b - 1), eb = mk_app(c.succ_id, {eb1});
                el.emit_apply_stmt(*c.add_succ, {ea, eb1});
                pf_add_pos(a, b - 1);
                pf_cong_succ(mk_add(ea, eb1), mk_nat(a + b - 1));
                pf_trans(mk_add(ea, eb), mk_app(c.succ_id, {mk_add(ea, eb1)}), mk_nat(a + b));
                return;
            }
            ENode ea = mk_nat(a), eb1 = mk_nat(b - 1), eb = mk_app(c.succ_id, {eb1});
            // ea + succ(eb1) = ea + (eb1 + 1) = (ea + eb1) + 1 = nat(a+b-1) + 1 = nat(a+b)
            pf_refl(ea); pf_succ_eq(eb1); pf_cong_add(ea, ea, eb, mk_add(eb1, one));
            el.emit_apply_stmt(*c.add_assoc, {ea, eb1, one}); pf_symm(mk_add(mk_add(ea, eb1), one), mk_add(ea, mk_add(eb1, one)));
            pf_trans(mk_add(ea, eb), mk_add(ea, mk_add(eb1, one)), mk_add(mk_add(ea, eb1), one));
            pf_add_pos(a, b - 1); pf_refl(one); pf_cong_add(mk_add(ea, eb1), mk_nat(a + b - 1), one, one);
            pf_trans(mk_add(ea, eb), mk_add(mk_add(ea, eb1), one), mk_add(mk_nat(a + b - 1), one));
            pf_succ_eq(mk_nat(a + b - 1)); pf_symm(mk_nat(a + b), mk_add(mk_nat(a + b - 1), one));
            pf_trans(mk_add(ea, eb), mk_add(mk_nat(a + b - 1), one), mk_nat(a + b));
        }

        void pf_add_int(int64_t a, int64_t b) {
            ENode ea = mk_nat(a), eb = mk_nat(b), er = mk_nat(a + b);
            if (a >= 0 && b >= 0) { pf_add_pos(a, b); return; }
            if (a == 0) { pf_zero_add(eb); return; }
            if (b == 0) { el.emit_apply_stmt(*c.add_zero, {ea}); return; }
            if (a < 0 && b < 0) {
                // (-pa) + (-pb) = -(pa + pb) = -(|a|+|b|)
                ENode pa = mk_nat(-a), pb = mk_nat(-b);
                pf_neg_add(pa, pb); pf_symm(mk_neg(mk_add(pa, pb)), mk_add(ea, eb));
                pf_add_pos(-a, -b); pf_cong_neg(mk_add(pa, pb), mk_nat(-a - b));
                pf_trans(mk_add(ea, eb), mk_neg(mk_add(pa, pb)), er);
                return;
            }
            // Mixed signs: reduce to positive >= negative via add_comm if needed
            if (a < 0 && b > 0) {
                el.emit_apply_stmt(*c.add_comm, {ea, eb});
                pf_add_int(b, a);
                pf_trans(mk_add(ea, eb), mk_add(eb, ea), er);
                return;
            }
            // Here a > 0, b < 0 (let pb = -b > 0)
            int64_t pb = -b;
            if (a == pb) { el.emit_apply_stmt(*c.add_neg_r, {ea}); return; }
            if (a > pb) {
                // a = (a-pb) + pb, so a + (-pb) = ((a-pb) + pb) + (-pb) = (a-pb) + (pb + (-pb)) = (a-pb) + 0 = a-pb
                int64_t d = a - pb;
                ENode ed = mk_nat(d), epb = mk_nat(pb);
                pf_add_pos(d, pb); pf_symm(mk_add(ed, epb), ea);
                pf_refl(eb); pf_cong_add(ea, mk_add(ed, epb), eb, eb);
                el.emit_apply_stmt(*c.add_assoc, {ed, epb, eb});
                pf_trans(mk_add(ea, eb), mk_add(mk_add(ed, epb), eb), mk_add(ed, mk_add(epb, eb)));
                pf_refl(ed); el.emit_apply_stmt(*c.add_neg_r, {epb}); pf_cong_add(ed, ed, mk_add(epb, eb), z);
                pf_trans(mk_add(ea, eb), mk_add(ed, mk_add(epb, eb)), mk_add(ed, z));
                el.emit_apply_stmt(*c.add_zero, {ed});
                pf_trans(mk_add(ea, eb), mk_add(ed, z), ed);
                return;
            }
            // a < pb: (-pb) = (-a) + (-(pb-a)), so a + (-pb) = (a + (-a)) + (-(pb-a)) = -(pb-a)
            int64_t d = pb - a;
            ENode ned = mk_neg(mk_nat(d)), nea = mk_neg(ea);
            pf_add_int(-a, -d); pf_symm(mk_add(nea, ned), eb);
            uint32_t s_eb = save_p();
            pf_refl(ea); load_p(s_eb); pf_cong_add(ea, ea, eb, mk_add(nea, ned));
            el.emit_apply_stmt(*c.add_assoc, {ea, nea, ned}); pf_symm(mk_add(mk_add(ea, nea), ned), mk_add(ea, mk_add(nea, ned)));
            pf_trans(mk_add(ea, eb), mk_add(ea, mk_add(nea, ned)), mk_add(mk_add(ea, nea), ned));
            el.emit_apply_stmt(*c.add_neg_r, {ea}); pf_refl(ned); pf_cong_add(mk_add(ea, nea), z, ned, ned);
            pf_trans(mk_add(ea, eb), mk_add(mk_add(ea, nea), ned), mk_add(z, ned));
            pf_zero_add(ned);
            pf_trans(mk_add(ea, eb), mk_add(z, ned), ned);
        }

        void pf_mul_pos(int64_t a, int64_t b) {
            if (b == 0) { pf_mul_zero(mk_nat(a)); return; }
            if (c.add_10 && a == 0) { pf_zero_mul(mk_nat(b)); return; }
            if (b == 1) { el.emit_apply_stmt(*c.mul_one, {mk_nat(a)}); return; }
            if (c.add_10 && a == 1) { pf_one_mul(mk_nat(b)); return; }
            if ((c.add_10 || b > 10) && a < b && c.mul_comm) {
                ENode ea = mk_nat(a), eb = mk_nat(b);
                el.emit_apply_stmt(*c.mul_comm, {ea, eb});
                pf_mul_pos(b, a);
                pf_trans(mk_mul(ea, eb), mk_mul(eb, ea), mk_nat(a * b));
                return;
            }
            if (b > 200 && !c.add_10) {
                throw CompileError("nat_ring unary Peano limit exceeded on multiplication operand " +
                                   std::to_string(b) + " (> 200 without add_10); decompose into base-10 steps", loc);
            }
            ENode ea = mk_nat(a), eb = mk_nat(b);
            if (c.add_10 && b >= 2 && (b % 2 == 0) && c.mul_add_l) {
                int64_t h = b / 2, ah = a * h;
                ENode eh = mk_nat(h), eah = mk_nat(ah), er = mk_nat(a * b);
                pf_refl(ea);
                pf_add_pos(h, h); pf_symm(mk_add(eh, eh), eb);
                pf_cong_mul(ea, ea, eb, mk_add(eh, eh));
                el.emit_apply_stmt(*c.mul_add_l, {ea, eh, eh});
                pf_trans(mk_mul(ea, eb), mk_mul(ea, mk_add(eh, eh)), mk_add(mk_mul(ea, eh), mk_mul(ea, eh)));
                pf_mul_pos(a, h);
                uint32_t s_ah = save_p();
                load_p(s_ah); load_p(s_ah);
                pf_cong_add(mk_mul(ea, eh), eah, mk_mul(ea, eh), eah);
                pf_trans(mk_mul(ea, eb), mk_add(mk_mul(ea, eh), mk_mul(ea, eh)), mk_add(eah, eah));
                pf_add_pos(ah, ah);
                pf_trans(mk_mul(ea, eb), mk_add(eah, eah), er);
                return;
            }
            ENode eb1 = mk_nat(b - 1);
            if (c.mul_succ) {
                el.emit_apply_stmt(*c.mul_succ, {ea, eb1});
                pf_mul_pos(a, b - 1); pf_refl(ea);
                pf_cong_add(mk_mul(ea, eb1), mk_nat(a * (b - 1)), ea, ea);
                pf_trans(mk_mul(ea, eb), mk_add(mk_mul(ea, eb1), ea), mk_add(mk_nat(a * (b - 1)), ea));
                pf_add_pos(a * (b - 1), a);
                pf_trans(mk_mul(ea, eb), mk_add(mk_nat(a * (b - 1)), ea), mk_nat(a * b));
                return;
            }
            // ea * succ(eb1) = ea * (eb1 + 1) = ea*eb1 + ea*1 = nat(a*(b-1)) + ea = nat(a*b)
            pf_refl(ea); pf_succ_eq(eb1); pf_cong_mul(ea, ea, eb, mk_add(eb1, one));
            el.emit_apply_stmt(*c.mul_add_l, {ea, eb1, one});
            pf_trans(mk_mul(ea, eb), mk_mul(ea, mk_add(eb1, one)), mk_add(mk_mul(ea, eb1), mk_mul(ea, one)));
            pf_mul_pos(a, b - 1); el.emit_apply_stmt(*c.mul_one, {ea});
            pf_cong_add(mk_mul(ea, eb1), mk_nat(a * (b - 1)), mk_mul(ea, one), ea);
            pf_trans(mk_mul(ea, eb), mk_add(mk_mul(ea, eb1), mk_mul(ea, one)), mk_add(mk_nat(a * (b - 1)), ea));
            pf_add_pos(a * (b - 1), a);
            pf_trans(mk_mul(ea, eb), mk_add(mk_nat(a * (b - 1)), ea), mk_nat(a * b));
        }

        void pf_mul_int(int64_t a, int64_t b) {
            ENode ea = mk_nat(a), eb = mk_nat(b);
            if (a == 0) { pf_zero_mul(eb); return; }
            if (b == 0) { pf_mul_zero(ea); return; }
            if (a > 0 && b > 0) { pf_mul_pos(a, b); return; }
            if (a > 0 && b < 0) {
                el.emit_apply_stmt(*c.mul_neg_r, {ea, mk_nat(-b)});
                pf_mul_pos(a, -b); pf_cong_neg(mk_mul(ea, mk_nat(-b)), mk_nat(a * (-b)));
                pf_trans(mk_mul(ea, eb), mk_neg(mk_mul(ea, mk_nat(-b))), mk_nat(a * b));
                return;
            }
            if (a < 0 && b > 0) {
                el.emit_apply_stmt(*c.mul_neg_l, {mk_nat(-a), eb});
                pf_mul_pos(-a, b); pf_cong_neg(mk_mul(mk_nat(-a), eb), mk_nat((-a) * b));
                pf_trans(mk_mul(ea, eb), mk_neg(mk_mul(mk_nat(-a), eb)), mk_nat(a * b));
                return;
            }
            el.emit_apply_stmt(*c.neg_mul_neg, {mk_nat(-a), mk_nat(-b)});
            pf_mul_pos(-a, -b);
            pf_trans(mk_mul(ea, eb), mk_mul(mk_nat(-a), mk_nat(-b)), mk_nat(a * b));
        }

        // Factor/unfactor single term: prove mk_term_node(t) = mk_mul(mk_nat(t.coeff), mk_mon(t.vars))
        void pf_term_to_cm(const PolyTerm& t) {
            ENode m = mk_mon(t.vars), tn = mk_term_node(t), cn = mk_nat(t.coeff), cm = mk_mul(cn, m);
            if (t.vars.empty()) { el.emit_apply_stmt(*c.mul_one, {cn}); pf_symm(cm, cn); return; }
            if (t.coeff == 1) { pf_one_mul(m); pf_symm(cm, m); return; }
            if (t.coeff == -1) { pf_neg_from_mul_neg1(m); pf_symm(cm, tn); return; }
            if (t.coeff > 0) { pf_refl(tn); return; }
            // t.coeff < -1: -(p*m) = (-p)*m
            ENode pm = mk_nat(-t.coeff);
            el.emit_apply_stmt(*c.mul_neg_l, {pm, m}); pf_symm(cm, tn);
        }
        void pf_cm_to_term(const PolyTerm& t) {
            ENode m = mk_mon(t.vars), tn = mk_term_node(t), cn = mk_nat(t.coeff), cm = mk_mul(cn, m);
            pf_term_to_cm(t); pf_symm(tn, cm);
        }

        // Combine like terms: prove t1 + t2 = (t1.coeff + t2.coeff == 0 ? 0 : term_node(sum))
        int64_t pf_combine_like(const PolyTerm& t1, const PolyTerm& t2) {
            int64_t s = t1.coeff + t2.coeff;
            ENode e1 = mk_term_node(t1), e2 = mk_term_node(t2), m = mk_mon(t1.vars);
            ENode c1 = mk_nat(t1.coeff), c2 = mk_nat(t2.coeff), cs = mk_nat(s);
            ENode lhs = mk_add(e1, e2);
            pf_term_to_cm(t1); pf_term_to_cm(t2);
            pf_cong_add(e1, mk_mul(c1, m), e2, mk_mul(c2, m));
            el.emit_apply_stmt(*c.mul_add_r, {c1, c2, m}); pf_symm(mk_mul(mk_add(c1, c2), m), mk_add(mk_mul(c1, m), mk_mul(c2, m)));
            pf_trans(lhs, mk_add(mk_mul(c1, m), mk_mul(c2, m)), mk_mul(mk_add(c1, c2), m));
            pf_add_int(t1.coeff, t2.coeff); pf_refl(m); pf_cong_mul(mk_add(c1, c2), cs, m, m);
            pf_trans(lhs, mk_mul(mk_add(c1, c2), m), mk_mul(cs, m));
            if (s == 0) {
                pf_zero_mul(m);
                pf_trans(lhs, mk_mul(cs, m), z);
            } else {
                pf_cm_to_term({t1.vars, s});
                pf_trans(lhs, mk_mul(cs, m), mk_term_node({t1.vars, s}));
            }
            return s;
        }

        // Canonical sorted Poly addition: pushes proof mk_add(mk_poly(P), mk_poly(Q)) = mk_poly(R)
        Poly pf_poly_add(const Poly& P, const Poly& Q) {
            if (P.empty()) { pf_zero_add(mk_poly_node(Q)); return Q; }
            if (Q.empty()) { el.emit_apply_stmt(*c.add_zero, {mk_poly_node(P)}); return P; }
            ENode ep = mk_poly_node(P), eq = mk_poly_node(Q), lhs = mk_add(ep, eq);
            PolyTerm ph = P[0], qh = Q[0];
            Poly Pt(P.begin() + 1, P.end()), Qt(Q.begin() + 1, Q.end());
            ENode eph = mk_term_node(ph), eqh = mk_term_node(qh);
            ENode ePt = mk_poly_node(Pt), eQt = mk_poly_node(Qt);

            if (vars_less(ph.vars, qh.vars)) {
                // (ph + Pt) + Q = ph + (Pt + Q)
                if (Pt.empty()) { pf_refl(lhs); Poly R = {ph}; R.insert(R.end(), Q.begin(), Q.end()); return R; }
                el.emit_apply_stmt(*c.add_assoc, {eph, ePt, eq});
                Poly Rt = pf_poly_add(Pt, Q);
                uint32_t s_rt = save_p();
                pf_refl(eph); load_p(s_rt); pf_cong_add(eph, eph, mk_add(ePt, eq), mk_poly_node(Rt));
                pf_trans(lhs, mk_add(eph, mk_add(ePt, eq)), mk_add(eph, mk_poly_node(Rt)));
                if (Rt.empty()) {
                    el.emit_apply_stmt(*c.add_zero, {eph});
                    pf_trans(lhs, mk_add(eph, z), eph);
                    return {ph};
                }
                Poly R = {ph}; R.insert(R.end(), Rt.begin(), Rt.end()); return R;
            }
            if (vars_less(qh.vars, ph.vars)) {
                // P + Q = Q + P -> (qh + Qt) + P = qh + (P + Qt)
                el.emit_apply_stmt(*c.add_comm, {ep, eq});
                if (Qt.empty()) {
                    Poly R = {qh}; R.insert(R.end(), P.begin(), P.end()); return R;
                }
                el.emit_apply_stmt(*c.add_assoc, {eqh, eQt, ep});
                pf_trans(lhs, mk_add(eq, ep), mk_add(eqh, mk_add(eQt, ep)));
                el.emit_apply_stmt(*c.add_comm, {eQt, ep});
                Poly Rt = pf_poly_add(P, Qt);
                pf_trans(mk_add(eQt, ep), mk_add(ep, eQt), mk_poly_node(Rt));
                uint32_t s_rt = save_p();
                pf_refl(eqh); load_p(s_rt); pf_cong_add(eqh, eqh, mk_add(eQt, ep), mk_poly_node(Rt));
                pf_trans(lhs, mk_add(eqh, mk_add(eQt, ep)), mk_add(eqh, mk_poly_node(Rt)));
                if (Rt.empty()) {
                    el.emit_apply_stmt(*c.add_zero, {eqh});
                    pf_trans(lhs, mk_add(eqh, z), eqh);
                    return {qh};
                }
                Poly R = {qh}; R.insert(R.end(), Rt.begin(), Rt.end()); return R;
            }
            // Same monomial: (ph + Pt) + (qh + Qt) = (ph + qh) + (Pt + Qt)
            PolyTerm sum_t{ph.vars, ph.coeff + qh.coeff};
            ENode cur_eq = lhs;
            if (Pt.empty() && Qt.empty()) {
                int64_t sc = pf_combine_like(ph, qh);
                if (sc == 0) return {};
                return {sum_t};
            }
            if (Pt.empty()) {
                // ph + (qh + Qt) = (ph + qh) + Qt
                el.emit_apply_stmt(*c.add_assoc, {eph, eqh, eQt}); pf_symm(mk_add(mk_add(eph, eqh), eQt), lhs);
                int64_t sc = pf_combine_like(ph, qh);
                ENode hs = sc == 0 ? z : mk_term_node(sum_t);
                pf_refl(eQt); pf_cong_add(mk_add(eph, eqh), hs, eQt, eQt);
                pf_trans(lhs, mk_add(mk_add(eph, eqh), eQt), mk_add(hs, eQt));
                if (sc == 0) { pf_zero_add(eQt); pf_trans(lhs, mk_add(z, eQt), eQt); return Qt; }
                Poly R = {sum_t}; R.insert(R.end(), Qt.begin(), Qt.end()); return R;
            }
            if (Qt.empty()) {
                // (ph + Pt) + qh = (ph + qh) + Pt
                el.emit_apply_stmt(*c.add_assoc, {eph, ePt, eqh});
                pf_refl(eph); el.emit_apply_stmt(*c.add_comm, {ePt, eqh}); pf_cong_add(eph, eph, mk_add(ePt, eqh), mk_add(eqh, ePt));
                pf_trans(lhs, mk_add(eph, mk_add(ePt, eqh)), mk_add(eph, mk_add(eqh, ePt)));
                el.emit_apply_stmt(*c.add_assoc, {eph, eqh, ePt}); pf_symm(mk_add(mk_add(eph, eqh), ePt), mk_add(eph, mk_add(eqh, ePt)));
                pf_trans(lhs, mk_add(eph, mk_add(eqh, ePt)), mk_add(mk_add(eph, eqh), ePt));
                int64_t sc = pf_combine_like(ph, qh);
                ENode hs = sc == 0 ? z : mk_term_node(sum_t);
                pf_refl(ePt); pf_cong_add(mk_add(eph, eqh), hs, ePt, ePt);
                pf_trans(lhs, mk_add(mk_add(eph, eqh), ePt), mk_add(hs, ePt));
                if (sc == 0) { pf_zero_add(ePt); pf_trans(lhs, mk_add(z, ePt), ePt); return Pt; }
                Poly R = {sum_t}; R.insert(R.end(), Pt.begin(), Pt.end()); return R;
            }
            // Both tails non-empty: (ph + Pt) + (qh + Qt) = (ph + qh) + (Pt + Qt)
            el.emit_apply_stmt(*c.add_assoc, {eph, ePt, eq});
            el.emit_apply_stmt(*c.add_assoc, {ePt, eqh, eQt}); pf_symm(mk_add(mk_add(ePt, eqh), eQt), mk_add(ePt, eq));
            el.emit_apply_stmt(*c.add_comm, {ePt, eqh}); pf_refl(eQt); pf_cong_add(mk_add(ePt, eqh), mk_add(eqh, ePt), eQt, eQt);
            pf_trans(mk_add(ePt, eq), mk_add(mk_add(ePt, eqh), eQt), mk_add(mk_add(eqh, ePt), eQt));
            el.emit_apply_stmt(*c.add_assoc, {eqh, ePt, eQt});
            pf_trans(mk_add(ePt, eq), mk_add(mk_add(eqh, ePt), eQt), mk_add(eqh, mk_add(ePt, eQt)));
            uint32_t s_mid = save_p();
            pf_refl(eph); load_p(s_mid); pf_cong_add(eph, eph, mk_add(ePt, eq), mk_add(eqh, mk_add(ePt, eQt)));
            pf_trans(lhs, mk_add(eph, mk_add(ePt, eq)), mk_add(eph, mk_add(eqh, mk_add(ePt, eQt))));
            el.emit_apply_stmt(*c.add_assoc, {eph, eqh, mk_add(ePt, eQt)});
            pf_symm(mk_add(mk_add(eph, eqh), mk_add(ePt, eQt)), mk_add(eph, mk_add(eqh, mk_add(ePt, eQt))));
            pf_trans(lhs, mk_add(eph, mk_add(eqh, mk_add(ePt, eQt))), mk_add(mk_add(eph, eqh), mk_add(ePt, eQt)));

            int64_t sc = pf_combine_like(ph, qh);
            ENode hs = sc == 0 ? z : mk_term_node(sum_t);
            Poly Rt = pf_poly_add(Pt, Qt);
            ENode eRt = mk_poly_node(Rt);
            pf_cong_add(mk_add(eph, eqh), hs, mk_add(ePt, eQt), eRt);
            pf_trans(lhs, mk_add(mk_add(eph, eqh), mk_add(ePt, eQt)), mk_add(hs, eRt));
            if (sc == 0) {
                pf_zero_add(eRt); pf_trans(lhs, mk_add(z, eRt), eRt); return Rt;
            }
            if (Rt.empty()) {
                el.emit_apply_stmt(*c.add_zero, {hs}); pf_trans(lhs, mk_add(hs, z), hs); return {sum_t};
            }
            (void)cur_eq;
            Poly R = {sum_t}; R.insert(R.end(), Rt.begin(), Rt.end()); return R;
        }

        // Canonical sorted monomial multiplication: mk_mul(mk_mon(A), mk_mon(B)) = mk_mon(merge(A, B))
        std::vector<ENode> pf_mon_mul(const std::vector<ENode>& A, const std::vector<ENode>& B) {
            if (A.empty()) { pf_one_mul(mk_mon(B)); return B; }
            if (B.empty()) { el.emit_apply_stmt(*c.mul_one, {mk_mon(A)}); return A; }
            ENode ea = mk_mon(A), eb = mk_mon(B), lhs = mk_mul(ea, eb);
            ENode ah = A[0], bh = B[0];
            std::vector<ENode> At(A.begin() + 1, A.end()), Bt(B.begin() + 1, B.end());
            ENode eAt = mk_mon(At), eBt = mk_mon(Bt);
            if (!(bh < ah)) {
                if (At.empty()) { pf_refl(lhs); std::vector<ENode> R = {ah}; R.insert(R.end(), B.begin(), B.end()); return R; }
                el.emit_apply_stmt(*c.mul_assoc, {ah, eAt, eb});
                std::vector<ENode> Rt = pf_mon_mul(At, B);
                uint32_t s_rt = save_p();
                pf_refl(ah); load_p(s_rt); pf_cong_mul(ah, ah, mk_mul(eAt, eb), mk_mon(Rt));
                pf_trans(lhs, mk_mul(ah, mk_mul(eAt, eb)), mk_mul(ah, mk_mon(Rt)));
                std::vector<ENode> R = {ah}; R.insert(R.end(), Rt.begin(), Rt.end()); return R;
            }
            el.emit_apply_stmt(*c.mul_comm, {ea, eb});
            if (Bt.empty()) { std::vector<ENode> R = {bh}; R.insert(R.end(), A.begin(), A.end()); return R; }
            el.emit_apply_stmt(*c.mul_assoc, {bh, eBt, ea});
            pf_trans(lhs, mk_mul(eb, ea), mk_mul(bh, mk_mul(eBt, ea)));
            el.emit_apply_stmt(*c.mul_comm, {eBt, ea});
            std::vector<ENode> Rt = pf_mon_mul(A, Bt);
            pf_trans(mk_mul(eBt, ea), mk_mul(ea, eBt), mk_mon(Rt));
            uint32_t s_rt = save_p();
            pf_refl(bh); load_p(s_rt); pf_cong_mul(bh, bh, mk_mul(eBt, ea), mk_mon(Rt));
            pf_trans(lhs, mk_mul(bh, mk_mul(eBt, ea)), mk_mul(bh, mk_mon(Rt)));
            std::vector<ENode> R = {bh}; R.insert(R.end(), Rt.begin(), Rt.end()); return R;
        }

        // Single term * single term -> single PolyTerm (with fast paths for unit coeffs +-1!)
        PolyTerm pf_term_mul(const PolyTerm& t1, const PolyTerm& t2) {
            ENode e1 = mk_term_node(t1), e2 = mk_term_node(t2), lhs = mk_mul(e1, e2);
            ENode c1 = mk_nat(t1.coeff), c2 = mk_nat(t2.coeff), m1 = mk_mon(t1.vars), m2 = mk_mon(t2.vars);
            // Fast path 1: (+1 * m1) * (+1 * m2) = m1 * m2 (1 step instead of 22!)
            if (t1.coeff == 1 && t2.coeff == 1 && !t1.vars.empty() && !t2.vars.empty()) {
                std::vector<ENode> nvs = pf_mon_mul(t1.vars, t2.vars);
                return {nvs, 1};
            }
            // Fast path 2: (-m1) * (-m2) = m1 * m2 (2 steps instead of 22!)
            if (t1.coeff == -1 && t2.coeff == -1 && !t1.vars.empty() && !t2.vars.empty()) {
                el.emit_apply_stmt(*c.neg_mul_neg, {m1, m2});
                std::vector<ENode> nvs = pf_mon_mul(t1.vars, t2.vars);
                pf_trans(lhs, mk_mul(m1, m2), mk_mon(nvs));
                return {nvs, 1};
            }
            // Fast path 3: m1 * (-m2) = -(m1 * m2) (3 steps instead of 22!)
            if (t1.coeff == 1 && t2.coeff == -1 && !t1.vars.empty() && !t2.vars.empty()) {
                el.emit_apply_stmt(*c.mul_neg_r, {m1, m2});
                std::vector<ENode> nvs = pf_mon_mul(t1.vars, t2.vars);
                pf_cong_neg(mk_mul(m1, m2), mk_mon(nvs));
                pf_trans(lhs, mk_neg(mk_mul(m1, m2)), mk_neg(mk_mon(nvs)));
                return {nvs, -1};
            }
            // Fast path 4: (-m1) * m2 = -(m1 * m2) (3 steps instead of 22!)
            if (t1.coeff == -1 && t2.coeff == 1 && !t1.vars.empty() && !t2.vars.empty()) {
                el.emit_apply_stmt(*c.mul_neg_l, {m1, m2});
                std::vector<ENode> nvs = pf_mon_mul(t1.vars, t2.vars);
                pf_cong_neg(mk_mul(m1, m2), mk_mon(nvs));
                pf_trans(lhs, mk_neg(mk_mul(m1, m2)), mk_neg(mk_mon(nvs)));
                return {nvs, -1};
            }
            // Fast path 5: unit scalar * unit monomial or scalar * 1
            if (t1.vars.empty() && t1.coeff == 1) { pf_one_mul(e2); return t2; }
            if (t2.vars.empty() && t2.coeff == 1) { el.emit_apply_stmt(*c.mul_one, {e1}); return t1; }
            // Fast path 6: (pos_c1 * m1) * (pos_c2 * m2) skips redundant pf_refl on c*m!
            // (c1 * m1) * (c2 * m2) = (c1 * c2) * (m1 * m2)
            pf_term_to_cm(t1); pf_term_to_cm(t2);
            pf_cong_mul(e1, mk_mul(c1, m1), e2, mk_mul(c2, m2));
            ENode cm1 = mk_mul(c1, m1), cm2 = mk_mul(c2, m2);
            el.emit_apply_stmt(*c.mul_assoc, {c1, m1, cm2});
            pf_trans(lhs, mk_mul(cm1, cm2), mk_mul(c1, mk_mul(m1, cm2)));
            el.emit_apply_stmt(*c.mul_assoc, {m1, c2, m2}); pf_symm(mk_mul(mk_mul(m1, c2), m2), mk_mul(m1, cm2));
            el.emit_apply_stmt(*c.mul_comm, {m1, c2}); pf_refl(m2); pf_cong_mul(mk_mul(m1, c2), mk_mul(c2, m1), m2, m2);
            pf_trans(mk_mul(m1, cm2), mk_mul(mk_mul(m1, c2), m2), mk_mul(mk_mul(c2, m1), m2));
            el.emit_apply_stmt(*c.mul_assoc, {c2, m1, m2});
            pf_trans(mk_mul(m1, cm2), mk_mul(mk_mul(c2, m1), m2), mk_mul(c2, mk_mul(m1, m2)));
            uint32_t s_m = save_p();
            pf_refl(c1); load_p(s_m); pf_cong_mul(c1, c1, mk_mul(m1, cm2), mk_mul(c2, mk_mul(m1, m2)));
            pf_trans(lhs, mk_mul(c1, mk_mul(m1, cm2)), mk_mul(c1, mk_mul(c2, mk_mul(m1, m2))));
            el.emit_apply_stmt(*c.mul_assoc, {c1, c2, mk_mul(m1, m2)}); pf_symm(mk_mul(mk_mul(c1, c2), mk_mul(m1, m2)), mk_mul(c1, mk_mul(c2, mk_mul(m1, m2))));
            pf_trans(lhs, mk_mul(c1, mk_mul(c2, mk_mul(m1, m2))), mk_mul(mk_mul(c1, c2), mk_mul(m1, m2)));

            int64_t nc = t1.coeff * t2.coeff;
            pf_mul_int(t1.coeff, t2.coeff);
            std::vector<ENode> nvs = pf_mon_mul(t1.vars, t2.vars);
            PolyTerm R{nvs, nc};
            pf_cong_mul(mk_mul(c1, c2), mk_nat(nc), mk_mul(m1, m2), mk_mon(nvs));
            pf_trans(lhs, mk_mul(mk_mul(c1, c2), mk_mul(m1, m2)), mk_mul(mk_nat(nc), mk_mon(nvs)));
            pf_cm_to_term(R);
            pf_trans(lhs, mk_mul(mk_nat(nc), mk_mon(nvs)), mk_term_node(R));
            return R;
        }

        // Single term * Poly
        Poly pf_term_mul_poly(const PolyTerm& t, const Poly& Q) {
            if (Q.empty()) { pf_mul_zero(mk_term_node(t)); return {}; }
            if (Q.size() == 1) return {pf_term_mul(t, Q[0])};
            ENode et = mk_term_node(t), eq = mk_poly_node(Q), lhs = mk_mul(et, eq);
            PolyTerm qh = Q[0]; Poly Qt(Q.begin() + 1, Q.end());
            el.emit_apply_stmt(*c.mul_add_l, {et, mk_term_node(qh), mk_poly_node(Qt)});
            PolyTerm r0 = pf_term_mul(t, qh);
            Poly r1 = pf_term_mul_poly(t, Qt);
            pf_cong_add(mk_mul(et, mk_term_node(qh)), mk_term_node(r0), mk_mul(et, mk_poly_node(Qt)), mk_poly_node(r1));
            pf_trans(lhs, mk_add(mk_mul(et, mk_term_node(qh)), mk_mul(et, mk_poly_node(Qt))), mk_add(mk_term_node(r0), mk_poly_node(r1)));
            // Translation invariance of vars_less: r0 is already strictly less than r1[0].
            if (!r1.empty() && vars_less(r0.vars, r1[0].vars)) {
                Poly R;
                R.reserve(1 + r1.size());
                R.push_back(r0);
                R.insert(R.end(), r1.begin(), r1.end());
                return R;
            }
            Poly R = pf_poly_add({r0}, r1);
            pf_trans(lhs, mk_add(mk_term_node(r0), mk_poly_node(r1)), mk_poly_node(R));
            return R;
        }

        // Proves mk_poly_node(P) = mk_add(mk_poly_node(L), mk_poly_node(R)) for P = L ++ R
        void pf_poly_split(const Poly& P, size_t mid) {
            Poly L(P.begin(), P.begin() + ptrdiff_t(mid));
            Poly R(P.begin() + ptrdiff_t(mid), P.end());
            if (mid == 1) { pf_refl(mk_poly_node(P)); return; }
            ENode p0 = mk_term_node(P[0]);
            Poly Ptail(P.begin() + 1, P.end());
            Poly Ltail(L.begin() + 1, L.end());
            ENode ePtail = mk_poly_node(Ptail), eLtail = mk_poly_node(Ltail), eR = mk_poly_node(R);
            pf_refl(p0);
            pf_poly_split(Ptail, mid - 1);
            pf_cong_add(p0, p0, ePtail, mk_add(eLtail, eR));
            el.emit_apply_stmt(*c.add_assoc, {p0, eLtail, eR});
            pf_symm(mk_add(mk_add(p0, eLtail), eR), mk_add(p0, mk_add(eLtail, eR)));
            pf_trans(mk_poly_node(P), mk_add(p0, mk_add(eLtail, eR)), mk_add(mk_poly_node(L), eR));
        }

        // Poly * Poly (balanced divide-and-conquer for |P| >= 4)
        Poly pf_poly_mul(const Poly& P, const Poly& Q) {
            if (P.empty()) { pf_zero_mul(mk_poly_node(Q)); return {}; }
            if (Q.empty()) { pf_mul_zero(mk_poly_node(P)); return {}; }
            if (P.size() == 1) return pf_term_mul_poly(P[0], Q);
            ENode ep = mk_poly_node(P), eq = mk_poly_node(Q), lhs = mk_mul(ep, eq);
            if (P.size() >= 4) {
                size_t mid = P.size() / 2;
                Poly L(P.begin(), P.begin() + ptrdiff_t(mid));
                Poly R(P.begin() + ptrdiff_t(mid), P.end());
                ENode eL = mk_poly_node(L), eR = mk_poly_node(R);
                pf_poly_split(P, mid);
                pf_refl(eq);
                pf_cong_mul(ep, mk_add(eL, eR), eq, eq);
                el.emit_apply_stmt(*c.mul_add_r, {eL, eR, eq});
                pf_trans(lhs, mk_mul(mk_add(eL, eR), eq), mk_add(mk_mul(eL, eq), mk_mul(eR, eq)));
                Poly r0 = pf_poly_mul(L, Q);
                Poly r1 = pf_poly_mul(R, Q);
                pf_cong_add(mk_mul(eL, eq), mk_poly_node(r0), mk_mul(eR, eq), mk_poly_node(r1));
                pf_trans(lhs, mk_add(mk_mul(eL, eq), mk_mul(eR, eq)), mk_add(mk_poly_node(r0), mk_poly_node(r1)));
                Poly res = pf_poly_add(r0, r1);
                pf_trans(lhs, mk_add(mk_poly_node(r0), mk_poly_node(r1)), mk_poly_node(res));
                return res;
            }
            PolyTerm ph = P[0]; Poly Pt(P.begin() + 1, P.end());
            el.emit_apply_stmt(*c.mul_add_r, {mk_term_node(ph), mk_poly_node(Pt), eq});
            Poly r0 = pf_term_mul_poly(ph, Q);
            Poly r1 = pf_poly_mul(Pt, Q);
            pf_cong_add(mk_mul(mk_term_node(ph), eq), mk_poly_node(r0), mk_mul(mk_poly_node(Pt), eq), mk_poly_node(r1));
            pf_trans(lhs, mk_add(mk_mul(mk_term_node(ph), eq), mk_mul(mk_poly_node(Pt), eq)), mk_add(mk_poly_node(r0), mk_poly_node(r1)));
            Poly R = pf_poly_add(r0, r1);
            pf_trans(lhs, mk_add(mk_poly_node(r0), mk_poly_node(r1)), mk_poly_node(R));
            return R;
        }

        // Negate Poly (ring mode)
        Poly pf_poly_neg(const Poly& P) {
            if (P.empty()) { pf_neg_zero(); return {}; }
            PolyTerm ph = P[0]; Poly Pt(P.begin() + 1, P.end());
            ENode eph = mk_term_node(ph), ePt = mk_poly_node(Pt);
            PolyTerm nph{ph.vars, -ph.coeff};
            auto neg_one_term = [&](const PolyTerm& t) {
                ENode et = mk_term_node(t), ent = mk_term_node({t.vars, -t.coeff});
                if (t.coeff < 0) {
                    // -(-x) = x
                    el.emit_apply_stmt(*c.neg_neg, {mk_term_node({t.vars, -t.coeff})});
                } else {
                    // t = (+p) * m -> -(p*m) = (-p)*m
                    pf_refl(mk_neg(et));
                    (void)ent;
                }
            };
            if (Pt.empty()) { neg_one_term(ph); return {nph}; }
            pf_neg_add(eph, ePt);
            neg_one_term(ph);
            Poly nPt = pf_poly_neg(Pt);
            pf_cong_add(mk_neg(eph), mk_term_node(nph), mk_neg(ePt), mk_poly_node(nPt));
            pf_trans(mk_neg(mk_poly_node(P)), mk_add(mk_neg(eph), mk_neg(ePt)), mk_add(mk_term_node(nph), mk_poly_node(nPt)));
            Poly R = {nph}; R.insert(R.end(), nPt.begin(), nPt.end()); return R;
        }

        bool as_nat_const(const ENode& n, int64_t& out) const {
            if (!n.is_var && n.id == c.zero_id && n.args.empty()) { out = 0; return true; }
            if (!n.is_var && n.id == c.succ_id && n.args.size() == 1) {
                int64_t sub = 0;
                if (as_nat_const(n.args[0], sub) && sub < 2000) { out = sub + 1; return true; }
            }
            return false;
        }

        // Main recursive expression normalizer: pushes proof e = mk_poly_node(R)
        Poly norm(const ENode& e) {
            if (!e.is_var && e.id == c.zero_id && e.args.empty()) { pf_refl(e); return {}; }
            int64_t k = 0;
            if (as_nat_const(e, k)) { pf_refl(e); return {{{}, k}}; }
            if (!e.is_var && e.id == c.succ_id && e.args.size() == 1) {
                pf_succ_eq(e.args[0]);
                Poly a = norm(e.args[0]);
                Poly one_p = {{{}, 1}};
                pf_refl(one);
                pf_cong_add(e.args[0], mk_poly_node(a), one, one);
                pf_trans(e, mk_add(e.args[0], one), mk_add(mk_poly_node(a), one));
                Poly R = pf_poly_add(a, one_p);
                pf_trans(e, mk_add(mk_poly_node(a), one), mk_poly_node(R));
                return R;
            }
            if (!e.is_var && e.id == c.add_id && e.args.size() == 2) {
                Poly a = norm(e.args[0]), b = norm(e.args[1]);
                pf_cong_add(e.args[0], mk_poly_node(a), e.args[1], mk_poly_node(b));
                Poly R = pf_poly_add(a, b);
                pf_trans(e, mk_add(mk_poly_node(a), mk_poly_node(b)), mk_poly_node(R));
                return R;
            }
            if (!e.is_var && e.id == c.mul_id && e.args.size() == 2) {
                Poly a = norm(e.args[0]), b = norm(e.args[1]);
                pf_cong_mul(e.args[0], mk_poly_node(a), e.args[1], mk_poly_node(b));
                Poly R = pf_poly_mul(a, b);
                pf_trans(e, mk_mul(mk_poly_node(a), mk_poly_node(b)), mk_poly_node(R));
                return R;
            }
            if (use_ring && !e.is_var && e.id == c.neg_id && e.args.size() == 1) {
                Poly a = norm(e.args[0]);
                pf_cong_neg(e.args[0], mk_poly_node(a));
                Poly R = pf_poly_neg(a);
                pf_trans(e, mk_neg(mk_poly_node(a)), mk_poly_node(R));
                return R;
            }
            if (use_ring && !e.is_var && e.id == c.sub_id && e.args.size() == 2) {
                el.emit_apply_stmt(*c.sub_def, {e.args[0], e.args[1]});
                Poly a = norm(e.args[0]);
                Poly b = norm(e.args[1]);
                pf_cong_neg(e.args[1], mk_poly_node(b));
                Poly nb = pf_poly_neg(b);
                pf_trans(mk_neg(e.args[1]), mk_neg(mk_poly_node(b)), mk_poly_node(nb));
                pf_cong_add(e.args[0], mk_poly_node(a), mk_neg(e.args[1]), mk_poly_node(nb));
                pf_trans(e, mk_add(e.args[0], mk_neg(e.args[1])), mk_add(mk_poly_node(a), mk_poly_node(nb)));
                Poly R = pf_poly_add(a, nb);
                pf_trans(e, mk_add(mk_poly_node(a), mk_poly_node(nb)), mk_poly_node(R));
                return R;
            }
            if (c.pow_id != UINT32_MAX && c.pow_zero && c.pow_succ && !e.is_var && e.id == c.pow_id && e.args.size() == 2) {
                int64_t exp = 0;
                if (as_nat_const(e.args[1], exp) && exp >= 0 && exp <= 8) {
                    if (exp == 0) {
                        el.emit_apply_stmt(*c.pow_zero, {e.args[0]});
                        return {{{}, 1}};
                    }
                    ENode prev_e = mk_nat(exp - 1);
                    ENode base_prev = mk_app(c.pow_id, {e.args[0], prev_e});
                    el.emit_apply_stmt(*c.pow_succ, {e.args[0], prev_e});
                    Poly rp = norm(base_prev);
                    Poly rb = norm(e.args[0]);
                    pf_cong_mul(base_prev, mk_poly_node(rp), e.args[0], mk_poly_node(rb));
                    pf_trans(e, mk_mul(base_prev, e.args[0]), mk_mul(mk_poly_node(rp), mk_poly_node(rb)));
                    Poly R = pf_poly_mul(rp, rb);
                    pf_trans(e, mk_mul(mk_poly_node(rp), mk_poly_node(rb)), mk_poly_node(R));
                    return R;
                }
            }
            // Atom (variable or uninterpreted function/term)
            pf_refl(e);
            return {{{e}, 1}};
        }
    };

    void prove_ring_eq(const ENode& goal, TacticStep::Kind kind, const std::vector<std::string>& /*unfolds*/, SrcLoc loc) {
        RingCfg cfg = detect_ring_cfg(loc);
        bool use_ring = (kind == TacticStep::Ring);
        if (kind == TacticStep::AcRefl) use_ring = cfg.has_ring;
        if (use_ring && !cfg.has_ring) {
            throw CompileError("ring tactic requires negation/subtraction axioms; use 'nat_ring;' for Nat semirings", loc);
        }
        ENode L = goal.args[0], R = goal.args[1];
        // Normalize both sides in a clean transaction using RingProver
        RingProver rp(*this, cfg, use_ring, loc);
        Poly pl = rp.norm(L);
        ENode cl = rp.mk_poly_node(pl);
        Poly pr = rp.norm(R);
        ENode cr = rp.mk_poly_node(pr);
        if (cl != cr) {
            throw CompileError("ring/nat_ring failed: sides do not match after normalization\n  LHS norm: " +
                               show_enode(cl) + "\n  RHS norm: " + show_enode(cr), loc);
        }
        rp.pf_symm(R, cr);
        rp.pf_trans(L, cl, R);
    }

    // =========================================================================
    // LAYER 1 BINARY PEANO NORMALIZER: `nat_bin`
    // Structural lookup of std/core/nat_bin theorems + O((log N)^2) ground eval.
    // =========================================================================
    struct BinCfg {
        uint32_t zero_id = UINT32_MAX, succ_id = UINT32_MAX;
        uint32_t add_id = UINT32_MAX, mul_id = UINT32_MAX;
        uint32_t bit0_id = UINT32_MAX, bit1_id = UINT32_MAX;
        const StmtInfo *cg_succ = nullptr, *cg_bit0 = nullptr, *cg_bit1 = nullptr;
        const StmtInfo *cg_add = nullptr, *cg_mul = nullptr;
        const StmtInfo *add_zero = nullptr, *zero_add = nullptr;
        const StmtInfo *mul_zero = nullptr, *zero_mul = nullptr;
        const StmtInfo *mul_one = nullptr, *one_mul = nullptr;
        const StmtInfo *succ_add = nullptr, *add_one_eq_succ = nullptr;
        const StmtInfo *bit0_zero = nullptr, *bit1_zero = nullptr;
        const StmtInfo *succ_bit0 = nullptr, *succ_bit1 = nullptr;
        const StmtInfo *dec_2_bin = nullptr;
        const StmtInfo *add_b00 = nullptr, *add_b01 = nullptr, *add_b10 = nullptr, *add_b11 = nullptr;
        const StmtInfo *sadd_0l = nullptr, *sadd_0r = nullptr;
        const StmtInfo *sadd_b00 = nullptr, *sadd_b01 = nullptr, *sadd_b10 = nullptr, *sadd_b11 = nullptr;
        const StmtInfo *mul_b0l = nullptr, *mul_b0r = nullptr, *mul_b11 = nullptr;
    };

    BinCfg detect_bin_cfg(SrcLoc loc) const {
        BinCfg c;
        if (!eq_refl_ || !eq_symm_ || !eq_trans_)
            throw CompileError("nat_bin requires eq_refl, eq_symm, eq_trans in spec", loc);
        match_term_id("zero", c.zero_id);
        match_term_id("succ", c.succ_id);
        match_term_id("add", c.add_id);
        match_term_id("mul", c.mul_id);
        match_term_id("bit0", c.bit0_id);
        match_term_id("bit1", c.bit1_id);
        if (c.zero_id == UINT32_MAX || c.succ_id == UINT32_MAX ||
            c.add_id == UINT32_MAX || c.mul_id == UINT32_MAX ||
            c.bit0_id == UINT32_MAX || c.bit1_id == UINT32_MAX) {
            throw CompileError("nat_bin requires zero, succ, add, mul, bit0, bit1 (import std/core/nat_bin.mspec)", loc);
        }
        ENode z = mk_app(c.zero_id, {});
        ENode one = mk_app(c.succ_id, {z});
        ENode two = mk_app(c.succ_id, {one});
        ENode v0 = mk_var(0), v1 = mk_var(1), v2 = mk_var(2), v3 = mk_var(3);
        auto un = [&](uint32_t id, const ENode& a) { return mk_app(id, {a}); };
        auto bin = [&](uint32_t id, const ENode& a, const ENode& b) { return mk_app(id, {a, b}); };
        uint32_t tgt_idx = cs_.stmt_idx.at(target_name_);
        auto usable = [&](const StmtInfo& s) { return s.is_axiom || s.spec_idx < tgt_idx; };

        for (const auto& [nm, st] : stmts_) {
            if (!usable(st)) continue;
            if (st.concl.is_var || st.concl.id != eq_term_idx_) continue;
            const ENode& L = st.concl.args[0], &R = st.concl.args[1];
            if (st.hyps.size() == 2 && st.binders.size() == 4 &&
                !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_ &&
                !st.hyps[1].is_var && st.hyps[1].id == eq_term_idx_ &&
                st.hyps[0].args[0] == v0 && st.hyps[0].args[1] == v1 &&
                st.hyps[1].args[0] == v2 && st.hyps[1].args[1] == v3) {
                if (L == bin(c.add_id, v0, v2) && R == bin(c.add_id, v1, v3)) c.cg_add = &st;
                if (L == bin(c.mul_id, v0, v2) && R == bin(c.mul_id, v1, v3)) c.cg_mul = &st;
                continue;
            }
            if (st.hyps.size() == 1 && !st.hyps[0].is_var && st.hyps[0].id == eq_term_idx_) {
                const ENode& hL = st.hyps[0].args[0], &hR = st.hyps[0].args[1];
                if (st.binders.size() == 2 && hL == v0 && hR == v1) {
                    if (L == un(c.succ_id, v0) && R == un(c.succ_id, v1)) c.cg_succ = &st;
                    if (L == un(c.bit0_id, v0) && R == un(c.bit0_id, v1)) c.cg_bit0 = &st;
                    if (L == un(c.bit1_id, v0) && R == un(c.bit1_id, v1)) c.cg_bit1 = &st;
                }
                continue;
            }
            if (!st.hyps.empty()) continue;
            if (st.binders.size() == 0) {
                if (L == un(c.bit0_id, z) && R == z) c.bit0_zero = &st;
                if (L == un(c.bit1_id, z) && R == one) c.bit1_zero = &st;
                if (L == two && R == un(c.bit0_id, one)) c.dec_2_bin = &st;
            } else if (st.binders.size() == 1) {
                if (L == bin(c.add_id, v0, z) && R == v0) c.add_zero = &st;
                if (L == bin(c.add_id, z, v0) && R == v0) c.zero_add = &st;
                if (L == bin(c.mul_id, v0, z) && R == z) c.mul_zero = &st;
                if (L == bin(c.mul_id, z, v0) && R == z) c.zero_mul = &st;
                if (L == bin(c.mul_id, v0, one) && R == v0) c.mul_one = &st;
                if (L == bin(c.mul_id, one, v0) && R == v0) c.one_mul = &st;
                if (L == bin(c.add_id, v0, one) && R == un(c.succ_id, v0)) c.add_one_eq_succ = &st;
                if (L == un(c.succ_id, un(c.bit0_id, v0)) && R == un(c.bit1_id, v0)) c.succ_bit0 = &st;
                if (L == un(c.succ_id, un(c.bit1_id, v0)) && R == un(c.bit0_id, un(c.succ_id, v0))) c.succ_bit1 = &st;
                if (L == un(c.succ_id, bin(c.add_id, z, v0)) && R == un(c.succ_id, v0)) c.sadd_0l = &st;
                if (L == un(c.succ_id, bin(c.add_id, v0, z)) && R == un(c.succ_id, v0)) c.sadd_0r = &st;
            } else if (st.binders.size() == 2) {
                if (L == bin(c.add_id, un(c.succ_id, v0), v1) && R == un(c.succ_id, bin(c.add_id, v0, v1))) c.succ_add = &st;
                if (L == bin(c.add_id, un(c.bit0_id, v0), un(c.bit0_id, v1)) && R == un(c.bit0_id, bin(c.add_id, v0, v1))) c.add_b00 = &st;
                if (L == bin(c.add_id, un(c.bit0_id, v0), un(c.bit1_id, v1)) && R == un(c.bit1_id, bin(c.add_id, v0, v1))) c.add_b01 = &st;
                if (L == bin(c.add_id, un(c.bit1_id, v0), un(c.bit0_id, v1)) && R == un(c.bit1_id, bin(c.add_id, v0, v1))) c.add_b10 = &st;
                if (L == bin(c.add_id, un(c.bit1_id, v0), un(c.bit1_id, v1)) && R == un(c.bit0_id, un(c.succ_id, bin(c.add_id, v0, v1)))) c.add_b11 = &st;
                if (L == un(c.succ_id, bin(c.add_id, un(c.bit0_id, v0), un(c.bit0_id, v1))) && R == un(c.bit1_id, bin(c.add_id, v0, v1))) c.sadd_b00 = &st;
                if (L == un(c.succ_id, bin(c.add_id, un(c.bit0_id, v0), un(c.bit1_id, v1))) && R == un(c.bit0_id, un(c.succ_id, bin(c.add_id, v0, v1)))) c.sadd_b01 = &st;
                if (L == un(c.succ_id, bin(c.add_id, un(c.bit1_id, v0), un(c.bit0_id, v1))) && R == un(c.bit0_id, un(c.succ_id, bin(c.add_id, v0, v1)))) c.sadd_b10 = &st;
                if (L == un(c.succ_id, bin(c.add_id, un(c.bit1_id, v0), un(c.bit1_id, v1))) && R == un(c.bit1_id, un(c.succ_id, bin(c.add_id, v0, v1)))) c.sadd_b11 = &st;
                if (L == bin(c.mul_id, un(c.bit0_id, v0), v1) && R == un(c.bit0_id, bin(c.mul_id, v0, v1))) c.mul_b0l = &st;
                if (L == bin(c.mul_id, v0, un(c.bit0_id, v1)) && R == un(c.bit0_id, bin(c.mul_id, v0, v1))) c.mul_b0r = &st;
                if (L == bin(c.mul_id, un(c.bit1_id, v0), un(c.bit1_id, v1)) && R == un(c.bit1_id, bin(c.add_id, bin(c.add_id, v0, v1), un(c.bit0_id, bin(c.mul_id, v0, v1))))) c.mul_b11 = &st;
            }
        }
        if (!c.cg_succ || !c.cg_bit0 || !c.cg_bit1 || !c.cg_add || !c.cg_mul ||
            !c.add_zero || !c.zero_add || !c.mul_zero || !c.zero_mul || !c.mul_one || !c.one_mul ||
            !c.succ_add || !c.add_one_eq_succ || !c.bit0_zero || !c.bit1_zero || !c.succ_bit0 || !c.succ_bit1 || !c.dec_2_bin ||
            !c.add_b00 || !c.add_b01 || !c.add_b10 || !c.add_b11 ||
            !c.sadd_0l || !c.sadd_0r || !c.sadd_b00 || !c.sadd_b01 || !c.sadd_b10 || !c.sadd_b11 ||
            !c.mul_b0l || !c.mul_b0r || !c.mul_b11) {
            throw CompileError("nat_bin missing required std/core/nat_bin theorems in spec", loc);
        }
        return c;
    }

    struct BinProver {
        Elaborator& el;
        const BinCfg& c;
        SrcLoc loc;
        ENode z, one;

        BinProver(Elaborator& e, const BinCfg& cfg, SrcLoc l)
            : el(e), c(cfg), loc(l),
              z(mk_app(cfg.zero_id, {})),
              one(mk_app(cfg.succ_id, {mk_app(cfg.zero_id, {})})) {}

        ENode mk_succ(const ENode& a) { return mk_app(c.succ_id, {a}); }
        ENode mk_b0(const ENode& a) { return mk_app(c.bit0_id, {a}); }
        ENode mk_b1(const ENode& a) { return mk_app(c.bit1_id, {a}); }
        ENode mk_add(const ENode& a, const ENode& b) { return mk_app(c.add_id, {a, b}); }
        ENode mk_mul(const ENode& a, const ENode& b) { return mk_app(c.mul_id, {a, b}); }

        bool is_zero(const ENode& e) const { return !e.is_var && e.id == c.zero_id && e.args.empty(); }
        bool is_one(const ENode& e) const { return !e.is_var && e.id == c.succ_id && e.args.size() == 1 && is_zero(e.args[0]); }
        bool is_b0(const ENode& e) const { return !e.is_var && e.id == c.bit0_id && e.args.size() == 1; }
        bool is_b1(const ENode& e) const { return !e.is_var && e.id == c.bit1_id && e.args.size() == 1; }

        void pf_refl(const ENode& a) { el.emit_apply_stmt(*el.eq_refl_, {a}); }
        void pf_symm(const ENode& a, const ENode& b) { el.emit_apply_stmt(*el.eq_symm_, {a, b}); }
        void pf_trans(const ENode& a, const ENode& b, const ENode& d) {
            el.emit_apply_stmt(*el.eq_trans_, {a, b, d});
        }
        void pf_cg_succ(const ENode& a, const ENode& b) { el.emit_apply_stmt(*c.cg_succ, {a, b}); }
        void pf_cg_b0(const ENode& a, const ENode& b) { el.emit_apply_stmt(*c.cg_bit0, {a, b}); }
        void pf_cg_b1(const ENode& a, const ENode& b) { el.emit_apply_stmt(*c.cg_bit1, {a, b}); }
        void pf_cg_add(const ENode& a, const ENode& b, const ENode& d, const ENode& f) { el.emit_apply_stmt(*c.cg_add, {a, b, d, f}); }
        void pf_cg_mul(const ENode& a, const ENode& b, const ENode& d, const ENode& f) { el.emit_apply_stmt(*c.cg_mul, {a, b, d, f}); }

        // Given canonical a, proves succ(a) = res and returns canonical res.
        ENode pf_bin_succ(const ENode& a) {
            if (is_zero(a)) { pf_refl(one); return one; }
            if (is_one(a)) { el.emit_apply_stmt(*c.dec_2_bin, {}); return mk_b0(one); }
            if (is_b0(a)) { el.emit_apply_stmt(*c.succ_bit0, {a.args[0]}); return mk_b1(a.args[0]); }
            // a == bit1(x)
            ENode x = a.args[0];
            el.emit_apply_stmt(*c.succ_bit1, {x});
            ENode sx = mk_succ(x);
            ENode rx = pf_bin_succ(x);
            pf_cg_b0(sx, rx);
            ENode res = mk_b0(rx);
            pf_trans(mk_succ(a), mk_b0(sx), res);
            return res;
        }

        // Given canonical a, b, proves succ(a + b) = res and returns canonical res.
        ENode pf_bin_succ_add(const ENode& a, const ENode& b) {
            if (is_zero(a)) {
                el.emit_apply_stmt(*c.sadd_0l, {b});
                ENode sb = pf_bin_succ(b);
                pf_trans(mk_succ(mk_add(a, b)), mk_succ(b), sb);
                return sb;
            }
            if (is_zero(b)) {
                el.emit_apply_stmt(*c.sadd_0r, {a});
                ENode sa = pf_bin_succ(a);
                pf_trans(mk_succ(mk_add(a, b)), mk_succ(a), sa);
                return sa;
            }
            if (is_one(a) || is_one(b)) {
                ENode s = pf_bin_add(a, b);
                pf_cg_succ(mk_add(a, b), s);
                ENode r = pf_bin_succ(s);
                pf_trans(mk_succ(mk_add(a, b)), mk_succ(s), r);
                return r;
            }
            ENode x = a.args[0], y = b.args[0];
            bool a1 = is_b1(a), b1 = is_b1(b);
            if (!a1 && !b1) {
                el.emit_apply_stmt(*c.sadd_b00, {x, y});
                ENode s = pf_bin_add(x, y);
                pf_cg_b1(mk_add(x, y), s);
                ENode res = mk_b1(s);
                pf_trans(mk_succ(mk_add(a, b)), mk_b1(mk_add(x, y)), res);
                return res;
            }
            if (!a1 && b1) el.emit_apply_stmt(*c.sadd_b01, {x, y});
            else if (a1 && !b1) el.emit_apply_stmt(*c.sadd_b10, {x, y});
            else el.emit_apply_stmt(*c.sadd_b11, {x, y});
            ENode s = pf_bin_succ_add(x, y);
            if (a1 && b1) {
                pf_cg_b1(mk_succ(mk_add(x, y)), s);
                ENode res = mk_b1(s);
                pf_trans(mk_succ(mk_add(a, b)), mk_b1(mk_succ(mk_add(x, y))), res);
                return res;
            }
            pf_cg_b0(mk_succ(mk_add(x, y)), s);
            ENode res = mk_b0(s);
            pf_trans(mk_succ(mk_add(a, b)), mk_b0(mk_succ(mk_add(x, y))), res);
            return res;
        }

        // Given canonical a, b, proves a + b = res and returns canonical res.
        ENode pf_bin_add(const ENode& a, const ENode& b) {
            if (is_zero(a)) { el.emit_apply_stmt(*c.zero_add, {b}); return b; }
            if (is_zero(b)) { el.emit_apply_stmt(*c.add_zero, {a}); return a; }
            if (is_one(a)) {
                el.emit_apply_stmt(*c.succ_add, {z, b});
                el.emit_apply_stmt(*c.sadd_0l, {b});
                pf_trans(mk_add(a, b), mk_succ(mk_add(z, b)), mk_succ(b));
                ENode sb = pf_bin_succ(b);
                pf_trans(mk_add(a, b), mk_succ(b), sb);
                return sb;
            }
            if (is_one(b)) {
                el.emit_apply_stmt(*c.add_one_eq_succ, {a});
                ENode sa = pf_bin_succ(a);
                pf_trans(mk_add(a, b), mk_succ(a), sa);
                return sa;
            }
            ENode x = a.args[0], y = b.args[0];
            bool a1 = is_b1(a), b1 = is_b1(b);
            if (a1 && b1) {
                el.emit_apply_stmt(*c.add_b11, {x, y});
                ENode s = pf_bin_succ_add(x, y);
                pf_cg_b0(mk_succ(mk_add(x, y)), s);
                ENode res = mk_b0(s);
                pf_trans(mk_add(a, b), mk_b0(mk_succ(mk_add(x, y))), res);
                return res;
            }
            if (!a1 && !b1) el.emit_apply_stmt(*c.add_b00, {x, y});
            else if (!a1 && b1) el.emit_apply_stmt(*c.add_b01, {x, y});
            else el.emit_apply_stmt(*c.add_b10, {x, y});
            ENode s = pf_bin_add(x, y);
            if (!a1 && !b1) {
                pf_cg_b0(mk_add(x, y), s);
                ENode res = mk_b0(s);
                pf_trans(mk_add(a, b), mk_b0(mk_add(x, y)), res);
                return res;
            }
            pf_cg_b1(mk_add(x, y), s);
            ENode res = mk_b1(s);
            pf_trans(mk_add(a, b), mk_b1(mk_add(x, y)), res);
            return res;
        }

        // Given canonical a, b, proves a * b = res and returns canonical res.
        ENode pf_bin_mul(const ENode& a, const ENode& b) {
            if (is_zero(a)) { el.emit_apply_stmt(*c.zero_mul, {b}); return z; }
            if (is_zero(b)) { el.emit_apply_stmt(*c.mul_zero, {a}); return z; }
            if (is_one(a)) { el.emit_apply_stmt(*c.one_mul, {b}); return b; }
            if (is_one(b)) { el.emit_apply_stmt(*c.mul_one, {a}); return a; }
            if (is_b0(a)) {
                ENode x = a.args[0];
                el.emit_apply_stmt(*c.mul_b0l, {x, b});
                ENode p = pf_bin_mul(x, b);
                pf_cg_b0(mk_mul(x, b), p);
                ENode res = mk_b0(p);
                pf_trans(mk_mul(a, b), mk_b0(mk_mul(x, b)), res);
                return res;
            }
            if (is_b0(b)) {
                ENode y = b.args[0];
                el.emit_apply_stmt(*c.mul_b0r, {a, y});
                ENode p = pf_bin_mul(a, y);
                pf_cg_b0(mk_mul(a, y), p);
                ENode res = mk_b0(p);
                pf_trans(mk_mul(a, b), mk_b0(mk_mul(a, y)), res);
                return res;
            }
            // Both bit1(x) and bit1(y)
            ENode x = a.args[0], y = b.args[0];
            el.emit_apply_stmt(*c.mul_b11, {x, y});
            ENode s_xy = pf_bin_add(x, y);
            ENode p_xy = pf_bin_mul(x, y);
            ENode bp = mk_b0(p_xy);
            pf_cg_b0(mk_mul(x, y), p_xy);
            ENode raw_inner = mk_add(mk_add(x, y), mk_b0(mk_mul(x, y)));
            pf_cg_add(mk_add(x, y), s_xy, mk_b0(mk_mul(x, y)), bp);
            ENode inner = pf_bin_add(s_xy, bp);
            pf_trans(raw_inner, mk_add(s_xy, bp), inner);
            pf_cg_b1(raw_inner, inner);
            ENode res = mk_b1(inner);
            pf_trans(mk_mul(a, b), mk_b1(raw_inner), res);
            return res;
        }

        // Recursively normalizes any ground Nat term built from 0, succ, bit0, bit1, +, *.
        ENode pf_bin_eval(const ENode& e) {
            if (e.is_var) {
                throw CompileError("nat_bin failed: ungrounded free variable in expression", loc);
            }
            if (is_zero(e)) { pf_refl(e); return z; }
            if (!e.is_var && e.id == c.succ_id && e.args.size() == 1) {
                ENode cx = pf_bin_eval(e.args[0]);
                pf_cg_succ(e.args[0], cx);
                ENode r = pf_bin_succ(cx);
                pf_trans(e, mk_succ(cx), r);
                return r;
            }
            if (is_b0(e)) {
                ENode cx = pf_bin_eval(e.args[0]);
                pf_cg_b0(e.args[0], cx);
                if (is_zero(cx)) {
                    el.emit_apply_stmt(*c.bit0_zero, {});
                    pf_trans(e, mk_b0(z), z);
                    return z;
                }
                return mk_b0(cx);
            }
            if (is_b1(e)) {
                ENode cx = pf_bin_eval(e.args[0]);
                pf_cg_b1(e.args[0], cx);
                if (is_zero(cx)) {
                    el.emit_apply_stmt(*c.bit1_zero, {});
                    pf_trans(e, mk_b1(z), one);
                    return one;
                }
                return mk_b1(cx);
            }
            if (!e.is_var && e.id == c.add_id && e.args.size() == 2) {
                ENode cx = pf_bin_eval(e.args[0]);
                ENode cy = pf_bin_eval(e.args[1]);
                pf_cg_add(e.args[0], cx, e.args[1], cy);
                ENode r = pf_bin_add(cx, cy);
                pf_trans(e, mk_add(cx, cy), r);
                return r;
            }
            if (!e.is_var && e.id == c.mul_id && e.args.size() == 2) {
                ENode cx = pf_bin_eval(e.args[0]);
                ENode cy = pf_bin_eval(e.args[1]);
                pf_cg_mul(e.args[0], cx, e.args[1], cy);
                ENode r = pf_bin_mul(cx, cy);
                pf_trans(e, mk_mul(cx, cy), r);
                return r;
            }
            throw CompileError("nat_bin failed: unsupported term '" + el.show_enode(e) + "'", loc);
        }
    };

    void prove_nat_bin_eq(const ENode& goal, SrcLoc loc) {
        BinCfg cfg = detect_bin_cfg(loc);
        ENode L = goal.args[0], R = goal.args[1];
        BinProver bp(*this, cfg, loc);
        ENode cl = bp.pf_bin_eval(L);
        ENode cr = bp.pf_bin_eval(R);
        if (cl != cr) {
            throw CompileError("nat_bin failed: sides do not match after binary normalization\n  LHS norm: " +
                               show_enode(cl) + "\n  RHS norm: " + show_enode(cr), loc);
        }
        bp.pf_symm(R, cr);
        bp.pf_trans(L, cl, R);
    }

    // =========================================================================
    // PILLAR 2: `linarith`, `ordered_ring`, `field_simp`
    // Pure Layer 1 proof emitters over std/algebra/ordered_{ring,field}.mspec.
    // Every emitted proof is checked by frozen 17-opcode libmathv-c & libmathv-rs.
    // =========================================================================
    struct OrderCfg {
        RingCfg rc;
        bool has_field = false;
        uint32_t le_id = UINT32_MAX, lt_id = UINT32_MAX;
        uint32_t ne_id = UINT32_MAX, inv_id = UINT32_MAX, div_id = UINT32_MAX;
        const StmtInfo *ord_refl = nullptr, *ord_trans = nullptr, *ord_eq_le = nullptr;
        const StmtInfo *ord_le_cong = nullptr, *ord_lt_cong = nullptr;
        const StmtInfo *ord_add_l = nullptr, *ord_mul_nonneg = nullptr;
        const StmtInfo *ord_zero_lt_one = nullptr, *ord_lt_imp_le = nullptr;
        const StmtInfo *ord_lt_trans_l = nullptr, *ord_lt_trans_r = nullptr;
        const StmtInfo *ord_lt_add_l = nullptr, *ord_lt_mul_pos = nullptr;
        const StmtInfo *ord_le_of_sub_nonneg = nullptr, *ord_sub_nonneg_of_le = nullptr;
        const StmtInfo *ord_lt_of_pos_sub = nullptr, *ord_pos_sub_of_lt = nullptr;
        const StmtInfo *ord_sq_nonneg = nullptr;
        const StmtInfo *f_mul_inv_r = nullptr, *f_div_def = nullptr;
        const StmtInfo *f_ne_zero_of_pos = nullptr, *f_ne_zero_of_neg = nullptr;
        const StmtInfo *f_mul_ne_zero = nullptr, *f_inv_pos = nullptr;
        const StmtInfo *f_inv_ne_zero = nullptr, *f_ne_symm = nullptr;
    };

    OrderCfg detect_order_cfg(SrcLoc loc) const {
        OrderCfg oc;
        oc.rc = detect_ring_cfg(loc);
        if (!oc.rc.has_ring) {
            throw CompileError("linarith/ordered_ring/field_simp require a commutative ring (with neg and sub)", loc);
        }
        match_term_id("le", oc.le_id);
        match_term_id("lt", oc.lt_id);
        match_term_id("ne", oc.ne_id);
        match_term_id("inv", oc.inv_id);
        match_term_id("div", oc.div_id);
        oc.ord_refl = find_stmt("ord_refl");
        oc.ord_trans = find_stmt("ord_trans");
        oc.ord_eq_le = find_stmt("ord_eq_le");
        oc.ord_le_cong = find_stmt("ord_le_cong");
        oc.ord_lt_cong = find_stmt("ord_lt_cong");
        oc.ord_add_l = find_stmt("ord_add_l");
        oc.ord_mul_nonneg = find_stmt("ord_mul_nonneg");
        oc.ord_zero_lt_one = find_stmt("ord_zero_lt_one");
        oc.ord_lt_imp_le = find_stmt("ord_lt_imp_le");
        oc.ord_lt_trans_l = find_stmt("ord_lt_trans_l");
        oc.ord_lt_trans_r = find_stmt("ord_lt_trans_r");
        oc.ord_lt_add_l = find_stmt("ord_lt_add_l");
        oc.ord_lt_mul_pos = find_stmt("ord_lt_mul_pos");
        oc.ord_le_of_sub_nonneg = find_stmt("ord_le_of_sub_nonneg");
        oc.ord_sub_nonneg_of_le = find_stmt("ord_sub_nonneg_of_le");
        oc.ord_lt_of_pos_sub = find_stmt("ord_lt_of_pos_sub");
        oc.ord_pos_sub_of_lt = find_stmt("ord_pos_sub_of_lt");
        oc.ord_sq_nonneg = find_stmt("ord_sq_nonneg");
        oc.f_mul_inv_r = find_stmt("f_mul_inv_r");
        oc.f_div_def = find_stmt("f_div_def");
        oc.f_ne_zero_of_pos = find_stmt("f_ne_zero_of_pos");
        oc.f_ne_zero_of_neg = find_stmt("f_ne_zero_of_neg");
        oc.f_mul_ne_zero = find_stmt("f_mul_ne_zero");
        oc.f_inv_pos = find_stmt("f_inv_pos");
        oc.f_inv_ne_zero = find_stmt("f_inv_ne_zero");
        oc.f_ne_symm = find_stmt("f_ne_symm");
        oc.has_field = (oc.ne_id != UINT32_MAX && oc.inv_id != UINT32_MAX && oc.div_id != UINT32_MAX &&
                        oc.f_mul_inv_r && oc.f_div_def && oc.f_ne_zero_of_pos && oc.f_mul_ne_zero && oc.f_inv_pos);
        return oc;
    }

    void require_order_axioms(const OrderCfg& oc, SrcLoc loc) const {
        if (oc.le_id == UINT32_MAX || oc.lt_id == UINT32_MAX ||
            !oc.ord_refl || !oc.ord_trans || !oc.ord_eq_le || !oc.ord_le_cong || !oc.ord_lt_cong ||
            !oc.ord_add_l || !oc.ord_mul_nonneg || !oc.ord_zero_lt_one || !oc.ord_lt_imp_le ||
            !oc.ord_lt_trans_l || !oc.ord_lt_trans_r || !oc.ord_lt_add_l || !oc.ord_lt_mul_pos ||
            !oc.ord_le_of_sub_nonneg || !oc.ord_sub_nonneg_of_le ||
            !oc.ord_lt_of_pos_sub || !oc.ord_pos_sub_of_lt) {
            throw CompileError("tactic requires std/algebra/ordered_ring.mspec axioms", loc);
        }
    }

    struct BTerm {
        std::vector<ENode> vars;
        BigInt coeff;
    };
    using BPoly = std::vector<BTerm>;

    static BPoly poly_to_bpoly(const Poly& p) {
        BPoly bp;
        for (const auto& t : p) {
            if (t.coeff == 0) continue;
            bp.push_back({t.vars, BigInt::from_i64(t.coeff)});
        }
        return bp;
    }
    static void bpoly_add_term(BPoly& p, const std::vector<ENode>& vars, const BigInt& c) {
        if (c.is_zero()) return;
        for (auto it = p.begin(); it != p.end(); ++it) {
            if (it->vars == vars) {
                it->coeff = BigInt::add(it->coeff, c);
                if (it->coeff.is_zero()) p.erase(it);
                return;
            }
            if (vars_less(vars, it->vars)) {
                p.insert(it, {vars, c});
                return;
            }
        }
        p.push_back({vars, c});
    }
    static BigInt bpoly_get(const BPoly& p, const std::vector<ENode>& vars) {
        for (const auto& t : p) if (t.vars == vars) return t.coeff;
        return {};
    }
    static BPoly bpoly_scale(const BPoly& p, const BigInt& s) {
        if (s.is_zero()) return {};
        BPoly r;
        for (const auto& t : p) r.push_back({t.vars, BigInt::mul(t.coeff, s)});
        return r;
    }
    static BPoly bpoly_sub(const BPoly& a, const BPoly& b) {
        BPoly r = a;
        for (const auto& t : b) bpoly_add_term(r, t.vars, t.coeff.neg());
        return r;
    }
    static BPoly bpoly_mul(const BPoly& a, const BPoly& b) {
        BPoly r;
        for (const auto& ta : a) {
            for (const auto& tb : b) {
                std::vector<ENode> vs;
                vs.reserve(ta.vars.size() + tb.vars.size());
                std::merge(ta.vars.begin(), ta.vars.end(), tb.vars.begin(), tb.vars.end(), std::back_inserter(vs));
                bpoly_add_term(r, vs, BigInt::mul(ta.coeff, tb.coeff));
            }
        }
        return r;
    }
    static bool is_even_vars(const std::vector<ENode>& vs, std::vector<ENode>& half_out) {
        half_out.clear();
        if (vs.size() % 2 != 0) return false;
        for (size_t i = 0; i < vs.size(); i += 2) {
            if (vs[i] != vs[i + 1]) return false;
            half_out.push_back(vs[i]);
        }
        return true;
    }
    static bool divide_vars(const std::vector<ENode>& full, const std::vector<ENode>& m, std::vector<ENode>& out) {
        out.clear();
        size_t i = 0, j = 0;
        while (i < full.size() && j < m.size()) {
            if (full[i] == m[j]) { i++; j++; }
            else if (full[i] < m[j]) { out.push_back(full[i++]); }
            else return false;
        }
        if (j != m.size()) return false;
        while (i < full.size()) out.push_back(full[i++]);
        return true;
    }
    static bool bigint_to_i64_safe(const BigInt& b, int64_t& out) {
        if (b.is_zero()) { out = 0; return true; }
        if (b.d.size() > 2) return false;
        uint64_t mag = uint64_t(b.d[0]) | (b.d.size() == 2 ? (uint64_t(b.d[1]) << 32) : 0ULL);
        if (mag > uint64_t(INT64_MAX)) return false;
        out = (b.sign < 0) ? -int64_t(mag) : int64_t(mag);
        return true;
    }
    static bool bpoly_to_poly_safe(const BPoly& bp, Poly& out) {
        out.clear();
        for (const auto& t : bp) {
            if (t.coeff.is_zero()) continue;
            int64_t v = 0;
            if (!bigint_to_i64_safe(t.coeff, v) || v > INT64_MAX / 4 || v < INT64_MIN / 4) return false;
            out.push_back({t.vars, v});
        }
        return true;
    }

    bool eval_poly_pure(const RingCfg& rc, const ENode& e, Poly& out) const {
        auto add_t = [&](Poly& p, const std::vector<ENode>& vs, int64_t c) {
            if (c == 0) return true;
            for (auto it = p.begin(); it != p.end(); ++it) {
                if (it->vars == vs) {
                    __int128 s = __int128(it->coeff) + __int128(c);
                    if (s > INT64_MAX / 8 || s < INT64_MIN / 8) return false;
                    it->coeff = int64_t(s);
                    if (it->coeff == 0) p.erase(it);
                    return true;
                }
                if (vars_less(vs, it->vars)) { p.insert(it, {vs, c}); return true; }
            }
            p.push_back({vs, c});
            return true;
        };
        auto as_nat = [&](const ENode& n, int64_t& k) {
            k = 0; ENode cur = n;
            while (!cur.is_var && cur.id == rc.succ_id && cur.args.size() == 1) { k++; if (k > 2000) return false; cur = cur.args[0]; }
            return !cur.is_var && cur.id == rc.zero_id && cur.args.empty();
        };
        int64_t k = 0;
        if (!e.is_var && e.id == rc.zero_id && e.args.empty()) { out.clear(); return true; }
        if (as_nat(e, k)) { out = (k == 0) ? Poly{} : Poly{{{}, k}}; return true; }
        if (!e.is_var && e.id == rc.succ_id && e.args.size() == 1) {
            Poly a; if (!eval_poly_pure(rc, e.args[0], a)) return false;
            out = a; return add_t(out, {}, 1);
        }
        if (!e.is_var && e.id == rc.add_id && e.args.size() == 2) {
            Poly a, b; if (!eval_poly_pure(rc, e.args[0], a) || !eval_poly_pure(rc, e.args[1], b)) return false;
            out = a; for (const auto& t : b) if (!add_t(out, t.vars, t.coeff)) return false;
            return true;
        }
        if (!e.is_var && e.id == rc.neg_id && e.args.size() == 1) {
            Poly a; if (!eval_poly_pure(rc, e.args[0], a)) return false;
            out = a; for (auto& t : out) t.coeff = -t.coeff;
            return true;
        }
        if (!e.is_var && e.id == rc.sub_id && e.args.size() == 2) {
            Poly a, b; if (!eval_poly_pure(rc, e.args[0], a) || !eval_poly_pure(rc, e.args[1], b)) return false;
            out = a; for (const auto& t : b) if (!add_t(out, t.vars, -t.coeff)) return false;
            return true;
        }
        if (!e.is_var && e.id == rc.mul_id && e.args.size() == 2) {
            Poly a, b; if (!eval_poly_pure(rc, e.args[0], a) || !eval_poly_pure(rc, e.args[1], b)) return false;
            out.clear();
            for (const auto& ta : a) {
                for (const auto& tb : b) {
                    __int128 pr = __int128(ta.coeff) * __int128(tb.coeff);
                    if (pr > INT64_MAX / 8 || pr < INT64_MIN / 8) return false;
                    std::vector<ENode> vs;
                    std::merge(ta.vars.begin(), ta.vars.end(), tb.vars.begin(), tb.vars.end(), std::back_inserter(vs));
                    if (!add_t(out, vs, int64_t(pr))) return false;
                }
            }
            return true;
        }
        if (rc.pow_id != UINT32_MAX && !e.is_var && e.id == rc.pow_id && e.args.size() == 2) {
            int64_t ex = 0;
            if (as_nat(e.args[1], ex) && ex >= 0 && ex <= 8) {
                Poly base; if (!eval_poly_pure(rc, e.args[0], base)) return false;
                out = {{{}, 1}};
                for (int64_t i = 0; i < ex; i++) {
                    Poly nxt;
                    for (const auto& ta : out) {
                        for (const auto& tb : base) {
                            __int128 pr = __int128(ta.coeff) * __int128(tb.coeff);
                            if (pr > INT64_MAX / 8 || pr < INT64_MIN / 8) return false;
                            std::vector<ENode> vs;
                            std::merge(ta.vars.begin(), ta.vars.end(), tb.vars.begin(), tb.vars.end(), std::back_inserter(vs));
                            if (!add_t(nxt, vs, int64_t(pr))) return false;
                        }
                    }
                    out = std::move(nxt);
                }
                return true;
            }
        }
        out = {{{e}, 1}};
        return true;
    }

    ENode mk_nat_enode(const RingCfg& rc, int64_t k) const {
        ENode cur = mk_app(rc.zero_id, {});
        for (int64_t i = 0; i < k; i++) cur = mk_app(rc.succ_id, {cur});
        return cur;
    }

    ENode mk_bpoly_enode(const RingCfg& rc, const BPoly& bp) const {
        if (bp.empty()) return mk_app(rc.zero_id, {});
        auto mk_int_node = [&](const BigInt& v) -> ENode {
            int64_t iv = 0;
            if (!bigint_to_i64_safe(v.abs(), iv) || iv > 1500) {
                throw CompileError("SOS coefficient exceeds safe ring literal bound");
            }
            ENode pos = mk_nat_enode(rc, iv);
            return (v.sign < 0) ? mk_app(rc.neg_id, {pos}) : pos;
        };
        auto term_node = [&](const BTerm& t) -> ENode {
            if (t.vars.empty()) return mk_int_node(t.coeff);
            ENode prod = t.vars[0];
            for (size_t i = 1; i < t.vars.size(); i++) prod = mk_app(rc.mul_id, {prod, t.vars[i]});
            if (t.coeff.sign > 0 && t.coeff.d.size() == 1 && t.coeff.d[0] == 1) return prod;
            if (t.coeff.sign < 0 && t.coeff.d.size() == 1 && t.coeff.d[0] == 1) return mk_app(rc.neg_id, {prod});
            return mk_app(rc.mul_id, {mk_int_node(t.coeff), prod});
        };
        ENode cur = term_node(bp[0]);
        for (size_t i = 1; i < bp.size(); i++) cur = mk_app(rc.add_id, {cur, term_node(bp[i])});
        return cur;
    }

    void emit_ring_eq_pair(const RingCfg& rc, const ENode& l, const ENode& r, SrcLoc loc) {
        if (l == r) { emit_apply_stmt(*eq_refl_, {l}); return; }
        RingProver rp(*this, rc, true, loc);
        Poly pl = rp.norm(l);
        ENode cl = rp.mk_poly_node(pl);
        Poly pr = rp.norm(r);
        ENode cr = rp.mk_poly_node(pr);
        if (cl != cr) {
            throw CompileError("internal ring equality mismatch: " + show_enode(l) + " != " + show_enode(r), loc);
        }
        rp.pf_symm(r, cr);
        rp.pf_trans(l, cl, r);
    }

    void emit_cast_le(const OrderCfg& oc, const ENode& fl, const ENode& fr, const ENode& tl, const ENode& tr, SrcLoc loc) {
        if (fl == tl && fr == tr) return;
        uint32_t s_p = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_ring_eq_pair(oc.rc, fl, tl, loc);
        emit_ring_eq_pair(oc.rc, fr, tr, loc);
        emit_raw_uvar(OP_LOAD_PROOF, s_p);
        emit_apply_stmt(*oc.ord_le_cong, {fl, tl, fr, tr});
    }

    void emit_cast_lt(const OrderCfg& oc, const ENode& fl, const ENode& fr, const ENode& tl, const ENode& tr, SrcLoc loc) {
        if (fl == tl && fr == tr) return;
        uint32_t s_p = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_ring_eq_pair(oc.rc, fl, tl, loc);
        emit_ring_eq_pair(oc.rc, fr, tr, loc);
        emit_raw_uvar(OP_LOAD_PROOF, s_p);
        emit_apply_stmt(*oc.ord_lt_cong, {fl, tl, fr, tr});
    }

    void emit_add_nonneg(const OrderCfg& oc, const ENode& a, const ENode& b, SrcLoc loc) {
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode ab = mk_app(oc.rc.add_id, {a, b});
        uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_a);
        emit_raw_uvar(OP_LOAD_PROOF, s_b);
        emit_apply_stmt(*oc.ord_add_l, {z, b, a});
        emit_cast_le(oc, mk_app(oc.rc.add_id, {a, z}), ab, a, ab, loc);
        emit_apply_stmt(*oc.ord_trans, {z, a, ab});
    }

    void emit_pos_add_nonneg(const OrderCfg& oc, const ENode& a, const ENode& b, SrcLoc loc) {
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode ab = mk_app(oc.rc.add_id, {a, b});
        uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_a);
        emit_raw_uvar(OP_LOAD_PROOF, s_b);
        emit_apply_stmt(*oc.ord_add_l, {z, b, a});
        emit_cast_le(oc, mk_app(oc.rc.add_id, {a, z}), ab, a, ab, loc);
        emit_apply_stmt(*oc.ord_lt_trans_l, {z, a, ab});
    }

    void emit_nonneg_add_pos(const OrderCfg& oc, const ENode& a, const ENode& b, SrcLoc loc) {
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode ab = mk_app(oc.rc.add_id, {a, b});
        uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_a);
        emit_raw_uvar(OP_LOAD_PROOF, s_b);
        emit_apply_stmt(*oc.ord_lt_add_l, {z, b, a});
        emit_cast_lt(oc, mk_app(oc.rc.add_id, {a, z}), ab, a, ab, loc);
        emit_apply_stmt(*oc.ord_lt_trans_r, {z, a, ab});
    }

    void emit_pos_add_pos(const OrderCfg& oc, const ENode& a, const ENode& b, SrcLoc loc) {
        ENode z = mk_app(oc.rc.zero_id, {});
        emit_apply_stmt(*oc.ord_lt_imp_le, {z, b});
        emit_pos_add_nonneg(oc, a, b, loc);
    }

    void emit_pos_int(const OrderCfg& oc, int64_t k, SrcLoc loc) {
        if (k <= 0) throw CompileError("internal error: emit_pos_int requires k > 0", loc);
        ENode z = mk_app(oc.rc.zero_id, {});
        if (k == 1) { emit_apply_stmt(*oc.ord_zero_lt_one, {}); return; }
        int64_t q = k / 2;
        emit_pos_int(oc, q, loc);
        uint32_t s_q = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        ENode qn = mk_nat_enode(oc.rc, q);
        emit_raw_uvar(OP_LOAD_PROOF, s_q);
        emit_raw_uvar(OP_LOAD_PROOF, s_q);
        emit_pos_add_pos(oc, qn, qn, loc);
        if (k % 2 == 0) {
            emit_cast_lt(oc, z, mk_app(oc.rc.add_id, {qn, qn}), z, mk_nat_enode(oc.rc, k), loc);
        } else {
            ENode one = mk_nat_enode(oc.rc, 1);
            emit_apply_stmt(*oc.ord_zero_lt_one, {});
            emit_pos_add_pos(oc, mk_app(oc.rc.add_id, {qn, qn}), one, loc);
            emit_cast_lt(oc, z, mk_app(oc.rc.add_id, {mk_app(oc.rc.add_id, {qn, qn}), one}), z, mk_nat_enode(oc.rc, k), loc);
        }
    }

    void emit_nonneg_int(const OrderCfg& oc, int64_t k, SrcLoc loc) {
        ENode z = mk_app(oc.rc.zero_id, {});
        if (k == 0) { emit_apply_stmt(*oc.ord_refl, {z}); return; }
        emit_pos_int(oc, k, loc);
        emit_apply_stmt(*oc.ord_lt_imp_le, {z, mk_nat_enode(oc.rc, k)});
    }

    void emit_scale_sign(const OrderCfg& oc, int64_t k, const ENode& a, bool strict, SrcLoc loc) {
        ENode kn = mk_nat_enode(oc.rc, k);
        if (strict) {
            emit_pos_int(oc, k, loc);
            uint32_t s_k = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_raw_uvar(OP_LOAD_PROOF, s_k);
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_apply_stmt(*oc.ord_lt_mul_pos, {kn, a});
        } else {
            emit_nonneg_int(oc, k, loc);
            uint32_t s_k = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_raw_uvar(OP_LOAD_PROOF, s_k);
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_apply_stmt(*oc.ord_mul_nonneg, {kn, a});
        }
    }

    void emit_cancel_pos_factor_int(const OrderCfg& oc, int64_t D, const ENode& target, bool strict, SrcLoc loc) {
        if (D == 1) return;
        if (!oc.has_field) {
            throw CompileError("proof requires rational scaling factor 1/" + std::to_string(D) +
                               "; import std/algebra/ordered_field.mspec", loc);
        }
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode Dn = mk_nat_enode(oc.rc, D);
        ENode invD = mk_app(oc.inv_id, {Dn});
        ENode Dt = mk_app(oc.rc.mul_id, {Dn, target});
        uint32_t s_dt = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_pos_int(oc, D, loc);
        uint32_t s_dpos = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_dpos);
        emit_apply_stmt(*oc.f_inv_pos, {Dn});
        if (!strict) emit_apply_stmt(*oc.ord_lt_imp_le, {z, invD});
        emit_raw_uvar(OP_LOAD_PROOF, s_dt);
        if (strict) emit_apply_stmt(*oc.ord_lt_mul_pos, {invD, Dt});
        else emit_apply_stmt(*oc.ord_mul_nonneg, {invD, Dt});
        uint32_t s_res = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_dpos);
        emit_apply_stmt(*oc.f_ne_zero_of_pos, {Dn});
        emit_apply_stmt(*oc.f_mul_inv_r, {Dn});
        ENode d_inv = mk_app(oc.rc.mul_id, {Dn, invD});
        ENode one = mk_nat_enode(oc.rc, 1);
        emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {invD, Dt}), mk_app(oc.rc.mul_id, {d_inv, target}), loc);
        uint32_t s_eq1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_apply_stmt(*eq_refl_, {target});
        emit_apply_stmt(*oc.rc.cg_mul, {d_inv, one, target, target});
        emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {one, target}), target, loc);
        emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {d_inv, target}), mk_app(oc.rc.mul_id, {one, target}), target});
        uint32_t s_eq2 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_eq1);
        emit_raw_uvar(OP_LOAD_PROOF, s_eq2);
        emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {invD, Dt}), mk_app(oc.rc.mul_id, {d_inv, target}), target});
        uint32_t s_eqt = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_apply_stmt(*eq_refl_, {z});
        emit_raw_uvar(OP_LOAD_PROOF, s_eqt);
        emit_raw_uvar(OP_LOAD_PROOF, s_res);
        if (strict) emit_apply_stmt(*oc.ord_lt_cong, {z, z, mk_app(oc.rc.mul_id, {invD, Dt}), target});
        else emit_apply_stmt(*oc.ord_le_cong, {z, z, mk_app(oc.rc.mul_id, {invD, Dt}), target});
    }

    static bool solve_farkas_simplex(const std::vector<Poly>& res,
                                     const std::vector<bool>& is_strict,
                                     const Poly& target,
                                     bool target_strict,
                                     BigRat& out_c0,
                                     std::vector<BigRat>& out_c) {
        size_t m = res.size();
        std::vector<std::vector<ENode>> monos;
        monos.push_back({});
        auto reg_mono = [&](const std::vector<ENode>& vs) {
            if (vs.empty()) return size_t(0);
            for (size_t i = 1; i < monos.size(); i++) if (monos[i] == vs) return i;
            monos.push_back(vs);
            return monos.size() - 1;
        };
        for (const auto& t : target) reg_mono(t.vars);
        for (const auto& p : res) for (const auto& t : p) reg_mono(t.vars);

        size_t n_rows = monos.size();
        size_t n_real = 1 + m;
        BigRat zero = BigRat::make(BigInt::from_i64(0), BigInt::from_i64(1));
        BigRat one  = BigRat::make(BigInt::from_i64(1), BigInt::from_i64(1));
        BigRat neg1 = BigRat::make(BigInt::from_i64(-1), BigInt::from_i64(1));

        std::vector<std::vector<BigRat>> A(n_rows, std::vector<BigRat>(n_real, zero));
        std::vector<BigRat> b(n_rows, zero);
        A[0][0] = one;
        for (const auto& t : target) b[reg_mono(t.vars)] = BigRat::make(BigInt::from_i64(t.coeff), BigInt::from_i64(1));
        for (size_t i = 0; i < m; i++) {
            for (const auto& t : res[i]) {
                A[reg_mono(t.vars)][1 + i] = BigRat::make(BigInt::from_i64(t.coeff), BigInt::from_i64(1));
            }
        }
        for (size_t r = 0; r < n_rows; r++) {
            if (b[r].num.sign < 0) {
                b[r] = BigRat::mul(b[r], neg1);
                for (size_t c = 0; c < n_real; c++) A[r][c] = BigRat::mul(A[r][c], neg1);
            }
        }
        std::vector<size_t> basis(n_rows, 0);
        size_t n_cols = n_real;
        for (size_t r = 0; r < n_rows; r++) {
            if (r == 0 && BigRat::cmp(A[0][0], one) == 0) {
                basis[0] = 0;
            } else {
                for (size_t rr = 0; rr < n_rows; rr++) A[rr].push_back(rr == r ? one : zero);
                basis[r] = n_cols++;
            }
        }

        auto pivot = [&](size_t pr, size_t pc) {
            BigRat piv = A[pr][pc];
            for (size_t c = 0; c < n_cols; c++) A[pr][c] = BigRat::div(A[pr][c], piv);
            b[pr] = BigRat::div(b[pr], piv);
            for (size_t r = 0; r < n_rows; r++) {
                if (r == pr) continue;
                BigRat f = A[r][pc];
                if (f.num.is_zero()) continue;
                for (size_t c = 0; c < n_cols; c++) A[r][c] = BigRat::sub(A[r][c], BigRat::mul(f, A[pr][c]));
                b[r] = BigRat::sub(b[r], BigRat::mul(f, b[pr]));
            }
            basis[pr] = pc;
        };

        auto run_simplex_max = [&](const std::vector<BigRat>& obj, size_t max_col, int max_iters, bool stop_on_pos) -> bool {
            for (int it = 0; it < max_iters; it++) {
                if (stop_on_pos) {
                    BigRat val = zero;
                    for (size_t r = 0; r < n_rows; r++) val = BigRat::add(val, BigRat::mul(obj[basis[r]], b[r]));
                    if (val.num.sign > 0 && !val.num.is_zero()) return true;
                }
                size_t enter = n_cols;
                for (size_t c = 0; c < max_col; c++) {
                    BigRat zc = zero;
                    for (size_t r = 0; r < n_rows; r++) zc = BigRat::add(zc, BigRat::mul(obj[basis[r]], A[r][c]));
                    BigRat rc = BigRat::sub(obj[c], zc);
                    if (rc.num.sign > 0 && !rc.num.is_zero()) { enter = c; break; }
                }
                if (enter == n_cols) return false;
                size_t leave = n_rows;
                BigRat best_ratio = zero;
                for (size_t r = 0; r < n_rows; r++) {
                    if (A[r][enter].num.sign <= 0 || A[r][enter].num.is_zero()) continue;
                    BigRat ratio = BigRat::div(b[r], A[r][enter]);
                    if (leave == n_rows || BigRat::cmp(ratio, best_ratio) < 0 ||
                        (BigRat::cmp(ratio, best_ratio) == 0 && basis[r] < basis[leave])) {
                        leave = r; best_ratio = ratio;
                    }
                }
                if (leave == n_rows) return stop_on_pos;
                pivot(leave, enter);
            }
            return false;
        };

        if (n_cols > n_real) {
            std::vector<BigRat> obj1(n_cols, zero);
            for (size_t c = n_real; c < n_cols; c++) obj1[c] = neg1;
            run_simplex_max(obj1, n_cols, 4000, false);
            for (size_t r = 0; r < n_rows; r++) {
                if (basis[r] >= n_real && !b[r].num.is_zero()) return false;
            }
            for (size_t r = 0; r < n_rows; r++) {
                if (basis[r] >= n_real) {
                    for (size_t c = 0; c < n_real; c++) {
                        if (!A[r][c].num.is_zero()) { pivot(r, c); break; }
                    }
                }
            }
        }

        auto check_strict_now = [&]() {
            for (size_t r = 0; r < n_rows; r++) {
                if (basis[r] == 0 && b[r].num.sign > 0 && !b[r].num.is_zero()) return true;
                if (basis[r] >= 1 && basis[r] < n_real && is_strict[basis[r] - 1] &&
                    b[r].num.sign > 0 && !b[r].num.is_zero()) return true;
            }
            return false;
        };
        if (target_strict && !check_strict_now()) {
            std::vector<BigRat> obj2(n_cols, zero);
            obj2[0] = one;
            for (size_t i = 0; i < m; i++) if (is_strict[i]) obj2[1 + i] = one;
            run_simplex_max(obj2, n_real, 2000, true);
            if (!check_strict_now()) {
                for (size_t c = 0; c < n_real; c++) {
                    BigRat zc = zero;
                    for (size_t r = 0; r < n_rows; r++) zc = BigRat::add(zc, BigRat::mul(obj2[basis[r]], A[r][c]));
                    BigRat rc = BigRat::sub(obj2[c], zc);
                    if (rc.num.sign > 0 && !rc.num.is_zero()) {
                        bool all_ok = true;
                        for (size_t r = 0; r < n_rows; r++) {
                            if (BigRat::cmp(b[r], A[r][c]) < 0) { all_ok = false; break; }
                        }
                        if (all_ok) {
                            out_c0 = zero; out_c.assign(m, zero);
                            if (c == 0) out_c0 = one; else out_c[c - 1] = one;
                            for (size_t r = 0; r < n_rows; r++) {
                                if (basis[r] >= n_real) continue;
                                BigRat v = BigRat::sub(b[r], A[r][c]);
                                if (basis[r] == 0) out_c0 = v; else out_c[basis[r] - 1] = v;
                            }
                            return true;
                        }
                    }
                }
                return false;
            }
        }

        out_c0 = zero;
        out_c.assign(m, zero);
        for (size_t r = 0; r < n_rows; r++) {
            if (basis[r] >= n_real) continue;
            if (basis[r] == 0) out_c0 = b[r];
            else out_c[basis[r] - 1] = b[r];
        }
        if (out_c0.num.sign < 0) return false;
        for (size_t i = 0; i < m; i++) if (out_c[i].num.sign < 0) return false;
        if (target_strict) {
            bool has_pos = (out_c0.num.sign > 0 && !out_c0.num.is_zero());
            for (size_t i = 0; i < m; i++) {
                if (is_strict[i] && out_c[i].num.sign > 0 && !out_c[i].num.is_zero()) { has_pos = true; break; }
            }
            if (!has_pos) return false;
        }
        return true;
    }

    struct OrderHyp {
        std::string name;
        ENode expr;
        bool is_eq = false;
        bool is_strict = false;
        ENode lhs, rhs;
        Poly residual;
    };

    std::vector<OrderHyp> collect_order_hyps(const OrderCfg& oc) const {
        std::vector<OrderHyp> out;
        auto push_prop = [&](const std::string& nm, const ENode& e) {
            if (e.is_var || e.args.size() != 2) return;
            if (e.id == oc.le_id || e.id == oc.lt_id) {
                Poly pl, pr;
                if (!eval_poly_pure(oc.rc, e.args[0], pl) || !eval_poly_pure(oc.rc, e.args[1], pr)) return;
                BPoly res = bpoly_sub(poly_to_bpoly(pr), poly_to_bpoly(pl));
                Poly rp; if (!bpoly_to_poly_safe(res, rp)) return;
                out.push_back({nm, e, false, e.id == oc.lt_id, e.args[0], e.args[1], std::move(rp)});
            } else if (e.id == eq_term_idx_) {
                Poly pl, pr;
                if (!eval_poly_pure(oc.rc, e.args[0], pl) || !eval_poly_pure(oc.rc, e.args[1], pr)) return;
                BPoly r1 = bpoly_sub(poly_to_bpoly(pr), poly_to_bpoly(pl));
                BPoly r2 = bpoly_sub(poly_to_bpoly(pl), poly_to_bpoly(pr));
                Poly rp1, rp2;
                if (bpoly_to_poly_safe(r1, rp1)) out.push_back({nm, e, true, false, e.args[0], e.args[1], std::move(rp1)});
                if (bpoly_to_poly_safe(r2, rp2)) out.push_back({nm, e, true, false, e.args[1], e.args[0], std::move(rp2)});
            }
        };
        for (const auto& [nm, hi] : hyp_map_) push_prop(nm, hi.expr);
        for (const auto& [nm, hi] : have_map_) push_prop(nm, hi.expr);
        return out;
    }

    bool try_prove_linarith_core(const OrderCfg& oc, const ENode& goal, SrcLoc loc, std::string* fail_msg) {
        if (goal.is_var || (goal.id != oc.le_id && goal.id != oc.lt_id)) {
            if (fail_msg) *fail_msg = "linarith requires a <= or < goal";
            return false;
        }
        bool strict = (goal.id == oc.lt_id);
        ENode L = goal.args[0], R = goal.args[1];
        Poly pl, pr;
        if (!eval_poly_pure(oc.rc, L, pl) || !eval_poly_pure(oc.rc, R, pr)) {
            if (fail_msg) *fail_msg = "linarith failed: goal polynomial overflowed safe bounds";
            return false;
        }
        Poly target;
        if (!bpoly_to_poly_safe(bpoly_sub(poly_to_bpoly(pr), poly_to_bpoly(pl)), target)) {
            if (fail_msg) *fail_msg = "linarith failed: residual polynomial overflowed";
            return false;
        }
        auto hyps = collect_order_hyps(oc);
        std::vector<Poly> res_p;
        std::vector<bool> res_s;
        for (const auto& h : hyps) { res_p.push_back(h.residual); res_s.push_back(h.is_strict); }

        BigRat c0;
        std::vector<BigRat> cs;
        if (!solve_farkas_simplex(res_p, res_s, target, strict, c0, cs)) {
            if (fail_msg) *fail_msg = "linarith failed: goal is not implied by a nonnegative linear combination of hypotheses";
            return false;
        }
        BigInt D = c0.den;
        for (const auto& ci : cs) {
            if (!ci.num.is_zero()) D = BigInt::mul(BigInt::div(D, BigInt::gcd(D, ci.den)), ci.den);
        }
        int64_t D_i = 0;
        if (!bigint_to_i64_safe(D, D_i) || D_i <= 0) {
            if (fail_msg) *fail_msg = "linarith failed: scaling denominator overflowed";
            return false;
        }
        if (D_i > 1 && !oc.has_field) {
            if (fail_msg) *fail_msg = "linarith found rational certificate requiring scaling factor D=" +
                                      std::to_string(D_i) + "; import std/algebra/ordered_field.mspec";
            return false;
        }
        int64_t k0 = 0;
        if (!bigint_to_i64_safe(BigInt::mul(c0.num, BigInt::div(D, c0.den)), k0) || k0 < 0) {
            if (fail_msg) *fail_msg = "linarith failed: constant weight overflowed";
            return false;
        }
        std::vector<int64_t> ks(cs.size(), 0);
        for (size_t i = 0; i < cs.size(); i++) {
            if (!bigint_to_i64_safe(BigInt::mul(cs[i].num, BigInt::div(D, cs[i].den)), ks[i]) || ks[i] < 0) {
                if (fail_msg) *fail_msg = "linarith failed: hypothesis weight overflowed";
                return false;
            }
        }
        ENode z = mk_app(oc.rc.zero_id, {});
        bool have_acc = false;
        ENode acc_e = z;
        bool acc_strict = false;
        auto push_term = [&](const ENode& te, bool t_strict) {
            if (!have_acc) { have_acc = true; acc_e = te; acc_strict = t_strict; return; }
            if (acc_strict && t_strict) emit_pos_add_pos(oc, acc_e, te, loc);
            else if (acc_strict && !t_strict) emit_pos_add_nonneg(oc, acc_e, te, loc);
            else if (!acc_strict && t_strict) emit_nonneg_add_pos(oc, acc_e, te, loc);
            else emit_add_nonneg(oc, acc_e, te, loc);
            acc_e = mk_app(oc.rc.add_id, {acc_e, te});
            acc_strict = acc_strict || t_strict;
        };
        if (k0 > 0) {
            if (strict && !have_acc) { emit_pos_int(oc, k0, loc); push_term(mk_nat_enode(oc.rc, k0), true); }
            else { emit_nonneg_int(oc, k0, loc); push_term(mk_nat_enode(oc.rc, k0), false); }
        }
        for (size_t i = 0; i < hyps.size(); i++) {
            if (ks[i] == 0) continue;
            const auto& h = hyps[i];
            ENode ref_out;
            emit_proof_ref(h.name, ref_out);
            ENode rdiff = mk_app(oc.rc.sub_id, {h.rhs, h.lhs});
            if (h.is_eq) {
                if (ref_out.args[0] != h.lhs) emit_apply_stmt(*eq_symm_, {ref_out.args[0], ref_out.args[1]});
                emit_apply_stmt(*oc.ord_eq_le, {h.lhs, h.rhs});
                emit_apply_stmt(*oc.ord_sub_nonneg_of_le, {h.lhs, h.rhs});
            } else if (h.is_strict) {
                emit_apply_stmt(*oc.ord_pos_sub_of_lt, {h.lhs, h.rhs});
            } else {
                emit_apply_stmt(*oc.ord_sub_nonneg_of_le, {h.lhs, h.rhs});
            }
            if (ks[i] == 1) {
                push_term(rdiff, h.is_strict);
            } else {
                emit_scale_sign(oc, ks[i], rdiff, h.is_strict, loc);
                push_term(mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, ks[i]), rdiff}), h.is_strict);
            }
        }
        if (!have_acc) {
            if (strict) { if (fail_msg) *fail_msg = "linarith missing strict positivity witness"; return false; }
            emit_apply_stmt(*oc.ord_refl, {z});
            acc_e = z;
        }
        ENode target_e = mk_app(oc.rc.sub_id, {R, L});
        ENode D_target = (D_i == 1) ? target_e : mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, D_i), target_e});
        if (strict) {
            if (!acc_strict) throw CompileError("linarith missing strict positivity witness", loc);
            emit_cast_lt(oc, z, acc_e, z, D_target, loc);
            emit_cancel_pos_factor_int(oc, D_i, target_e, true, loc);
            emit_apply_stmt(*oc.ord_lt_of_pos_sub, {L, R});
        } else {
            if (acc_strict) emit_apply_stmt(*oc.ord_lt_imp_le, {z, acc_e});
            emit_cast_le(oc, z, acc_e, z, D_target, loc);
            emit_cancel_pos_factor_int(oc, D_i, target_e, false, loc);
            emit_apply_stmt(*oc.ord_le_of_sub_nonneg, {L, R});
        }
        return true;
    }

    void prove_linarith(const ENode& goal, SrcLoc loc) {
        OrderCfg oc = detect_order_cfg(loc);
        require_order_axioms(oc, loc);
        std::string err;
        if (!try_prove_linarith_core(oc, goal, loc, &err)) throw CompileError(err, loc);
    }

    struct SosTerm { BigInt weight; BPoly q; };
    struct SosCert { BigInt scale_D; BigInt c0; std::vector<SosTerm> terms; };

    static bool try_sos_pairwise_int(BPoly cur, std::vector<SosTerm>& terms, BigInt& c0) {
        for (int iter = 0; iter < 16; iter++) {
            bool peeled = false;
            for (const auto& t : cur) {
                if (t.vars.empty() || t.coeff.is_zero()) continue;
                std::vector<ENode> dummy;
                if (is_even_vars(t.vars, dummy)) continue;
                size_t sz = t.vars.size();
                if (sz % 2 != 0) continue;
                BigInt two = BigInt::from_i64(2);
                auto [q2, r2] = BigInt::divmod_abs(t.coeff, two);
                if (!r2.is_zero()) continue;
                BigInt mag = q2.abs();
                uint64_t total_masks = (sz <= 12) ? (1ULL << sz) : 0;
                for (uint64_t mask = 1; mask < total_masks; mask++) {
                    std::vector<ENode> m1, m2;
                    for (size_t b = 0; b < sz; b++) {
                        if ((mask >> b) & 1ULL) m1.push_back(t.vars[b]);
                        else m2.push_back(t.vars[b]);
                    }
                    if (m1 == m2) continue;
                    std::vector<ENode> s1, s2;
                    std::merge(m1.begin(), m1.end(), m1.begin(), m1.end(), std::back_inserter(s1));
                    std::merge(m2.begin(), m2.end(), m2.begin(), m2.end(), std::back_inserter(s2));
                    BigInt c1 = bpoly_get(cur, s1), c2 = bpoly_get(cur, s2);
                    if (c1.sign > 0 && BigInt::cmp(c1, mag) >= 0 && c2.sign > 0 && BigInt::cmp(c2, mag) >= 0) {
                        BPoly q;
                        bpoly_add_term(q, m1, BigInt::from_i64(1));
                        bpoly_add_term(q, m2, t.coeff.sign < 0 ? BigInt::from_i64(-1) : BigInt::from_i64(1));
                        BPoly sq = bpoly_scale(bpoly_mul(q, q), mag);
                        cur = bpoly_sub(cur, sq);
                        terms.push_back({mag, std::move(q)});
                        peeled = true;
                        break;
                    }
                }
                if (peeled) break;
            }
            if (!peeled) break;
        }
        BigInt rem_c = BigInt::from_i64(0);
        for (const auto& t : cur) {
            if (t.vars.empty()) {
                if (t.coeff.sign < 0) return false;
                rem_c = t.coeff;
                continue;
            }
            std::vector<ENode> half;
            if (!is_even_vars(t.vars, half) || t.coeff.sign < 0) return false;
            BPoly q; bpoly_add_term(q, half, BigInt::from_i64(1));
            terms.push_back({t.coeff, std::move(q)});
        }
        c0 = rem_c;
        return true;
    }

    static bool try_sos_decompose(const BPoly& poly, bool strict, bool allow_scale, SosCert& out) {
        out.scale_D = BigInt::from_i64(1);
        out.c0 = BigInt::from_i64(0);
        out.terms.clear();
        if (poly.empty()) return !strict;
        {
            std::vector<SosTerm> pt;
            BigInt pc0;
            if (try_sos_pairwise_int(poly, pt, pc0)) {
                if (!strict || (!pc0.is_zero() && pc0.sign > 0)) {
                    out.scale_D = BigInt::from_i64(1);
                    out.c0 = pc0;
                    out.terms = std::move(pt);
                    return true;
                }
            }
        }
        BPoly cur = poly;
        BigInt total_D = BigInt::from_i64(1);
        std::vector<SosTerm> terms;
        for (int iter = 0; iter < 12; iter++) {
            if (cur.empty()) break;
            if (cur.size() == 1 && cur[0].vars.empty()) break;
            int best_idx = -1;
            std::vector<ENode> best_m;
            for (int i = int(cur.size()) - 1; i >= 0; i--) {
                if (cur[i].vars.empty() || cur[i].coeff.sign <= 0) continue;
                std::vector<ENode> half;
                if (is_even_vars(cur[i].vars, half)) {
                    best_idx = i; best_m = std::move(half); break;
                }
            }
            if (best_idx < 0) return false;
            BigInt a = cur[size_t(best_idx)].coeff;
            BigInt two_a = BigInt::mul(BigInt::from_i64(2), a);
            BPoly q_raw;
            bpoly_add_term(q_raw, best_m, two_a);
            for (size_t i = 0; i < cur.size(); i++) {
                if (int(i) == best_idx) continue;
                std::vector<ENode> other;
                if (divide_vars(cur[i].vars, best_m, other)) {
                    bpoly_add_term(q_raw, other, cur[i].coeff);
                }
            }
            BigInt g = two_a.abs();
            for (const auto& t : q_raw) g = BigInt::gcd(g, t.coeff);
            BPoly q;
            for (const auto& t : q_raw) bpoly_add_term(q, t.vars, BigInt::div(t.coeff, g));
            BigInt num_w = BigInt::mul(g, g);
            BigInt den_s = BigInt::mul(BigInt::from_i64(4), a);
            BigInt gs = BigInt::gcd(num_w, den_s);
            BigInt w_q = BigInt::div(num_w, gs);
            BigInt s_q = BigInt::div(den_s, gs);
            if (!allow_scale && !(s_q.d.size() == 1 && s_q.d[0] == 1)) return false;
            if (!(s_q.d.size() == 1 && s_q.d[0] == 1)) {
                total_D = BigInt::mul(total_D, s_q);
                for (auto& st : terms) st.weight = BigInt::mul(st.weight, s_q);
                cur = bpoly_scale(cur, s_q);
            }
            cur = bpoly_sub(cur, bpoly_scale(bpoly_mul(q, q), w_q));
            terms.push_back({w_q, std::move(q)});
        }
        BigInt c0 = BigInt::from_i64(0);
        if (!cur.empty()) {
            if (cur.size() != 1 || !cur[0].vars.empty() || cur[0].coeff.sign < 0) return false;
            c0 = cur[0].coeff;
        }
        if (strict && (c0.is_zero() || c0.sign <= 0)) return false;
        out.scale_D = total_D;
        out.c0 = c0;
        out.terms = std::move(terms);
        return true;
    }

    bool try_prove_sos_nonneg(const OrderCfg& oc, const ENode& expr, bool strict, SrcLoc loc, std::string* fail_msg) {
        if (!oc.ord_sq_nonneg) {
            if (fail_msg) *fail_msg = "ordered_ring requires ord_sq_nonneg in spec";
            return false;
        }
        Poly p;
        if (!eval_poly_pure(oc.rc, expr, p)) {
            if (fail_msg) *fail_msg = "ordered_ring failed: polynomial overflowed safe bounds";
            return false;
        }
        SosCert cert;
        if (!try_sos_decompose(poly_to_bpoly(p), strict, oc.has_field, cert)) {
            if (fail_msg) *fail_msg = "ordered_ring failed: could not decompose residual as a nonnegative sum of squares" +
                                      std::string(oc.has_field ? "" : " (note: fractional scaling requires ordered_field.mspec)");
            return false;
        }
        int64_t D_i = 0, c0_i = 0;
        if (!bigint_to_i64_safe(cert.scale_D, D_i) || D_i <= 0 ||
            !bigint_to_i64_safe(cert.c0, c0_i) || c0_i < 0) {
            if (fail_msg) *fail_msg = "ordered_ring failed: SOS certificate coefficients overflowed";
            return false;
        }
        if (D_i > 1 && !oc.has_field) {
            if (fail_msg) *fail_msg = "ordered_ring requires scaling factor D=" + std::to_string(D_i) +
                                      "; import std/algebra/ordered_field.mspec";
            return false;
        }
        ENode z = mk_app(oc.rc.zero_id, {});
        bool have_acc = false;
        ENode acc_e = z;
        bool acc_strict = false;
        auto push_sos_term = [&](const ENode& te, bool t_strict) {
            if (!have_acc) { have_acc = true; acc_e = te; acc_strict = t_strict; return; }
            if (acc_strict && t_strict) emit_pos_add_pos(oc, acc_e, te, loc);
            else if (acc_strict && !t_strict) emit_pos_add_nonneg(oc, acc_e, te, loc);
            else if (!acc_strict && t_strict) emit_nonneg_add_pos(oc, acc_e, te, loc);
            else emit_add_nonneg(oc, acc_e, te, loc);
            acc_e = mk_app(oc.rc.add_id, {acc_e, te});
            acc_strict = acc_strict || t_strict;
        };
        if (c0_i > 0) {
            if (strict) { emit_pos_int(oc, c0_i, loc); push_sos_term(mk_nat_enode(oc.rc, c0_i), true); }
            else { emit_nonneg_int(oc, c0_i, loc); push_sos_term(mk_nat_enode(oc.rc, c0_i), false); }
        }
        for (const auto& st : cert.terms) {
            int64_t wi = 0;
            if (!bigint_to_i64_safe(st.weight, wi) || wi <= 0) {
                if (fail_msg) *fail_msg = "ordered_ring failed: SOS weight overflowed";
                return false;
            }
            ENode qn = mk_bpoly_enode(oc.rc, st.q);
            ENode sq = mk_app(oc.rc.mul_id, {qn, qn});
            emit_apply_stmt(*oc.ord_sq_nonneg, {qn});
            if (wi == 1) {
                push_sos_term(sq, false);
            } else {
                emit_scale_sign(oc, wi, sq, false, loc);
                push_sos_term(mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, wi), sq}), false);
            }
        }
        if (!have_acc) {
            if (strict) { if (fail_msg) *fail_msg = "ordered_ring strict goal needs positive constant term"; return false; }
            emit_apply_stmt(*oc.ord_refl, {z});
            acc_e = z;
        }
        ENode D_expr = (D_i == 1) ? expr : mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, D_i), expr});
        if (strict) {
            emit_cast_lt(oc, z, acc_e, z, D_expr, loc);
            emit_cancel_pos_factor_int(oc, D_i, expr, true, loc);
        } else {
            if (acc_strict) emit_apply_stmt(*oc.ord_lt_imp_le, {z, acc_e});
            emit_cast_le(oc, z, acc_e, z, D_expr, loc);
            emit_cancel_pos_factor_int(oc, D_i, expr, false, loc);
        }
        return true;
    }

    void prove_ordered_ring(const ENode& goal, SrcLoc loc) {
        OrderCfg oc = detect_order_cfg(loc);
        require_order_axioms(oc, loc);
        if (goal.is_var || (goal.id != oc.le_id && goal.id != oc.lt_id))
            throw CompileError("ordered_ring requires a <= or < goal", loc);
        std::string lin_err;
        if (try_prove_linarith_core(oc, goal, loc, &lin_err)) return;
        bool strict = (goal.id == oc.lt_id);
        ENode L = goal.args[0], R = goal.args[1];
        ENode diff = mk_app(oc.rc.sub_id, {R, L});
        std::string sos_err;
        if (try_prove_sos_nonneg(oc, diff, strict, loc, &sos_err)) {
            if (strict) emit_apply_stmt(*oc.ord_lt_of_pos_sub, {L, R});
            else emit_apply_stmt(*oc.ord_le_of_sub_nonneg, {L, R});
            return;
        }
        throw CompileError(sos_err, loc);
    }

    bool contains_div_inv(const OrderCfg& oc, const ENode& e) const {
        if (e.is_var) return false;
        if (e.id == oc.div_id || e.id == oc.inv_id) return true;
        for (const auto& ch : e.args) if (contains_div_inv(oc, ch)) return true;
        return false;
    }

    bool try_prove_pos(const OrderCfg& oc, const ENode& d, SrcLoc loc, int depth = 0) {
        if (depth > 8) return false;
        ENode z = mk_app(oc.rc.zero_id, {});
        for (const auto& [nm, hi] : hyp_map_) if (hi.expr == mk_app(oc.lt_id, {z, d})) { ENode o; emit_proof_ref(nm, o); return true; }
        for (const auto& [nm, hi] : have_map_) if (hi.expr == mk_app(oc.lt_id, {z, d})) { ENode o; emit_proof_ref(nm, o); return true; }
        int64_t kv = 0;
        {
            ENode cur = d;
            while (!cur.is_var && cur.id == oc.rc.succ_id && cur.args.size() == 1) { kv++; if (kv > 1500) break; cur = cur.args[0]; }
            if (!cur.is_var && cur.id == oc.rc.zero_id && cur.args.empty() && kv > 0 && kv <= 1500) {
                emit_pos_int(oc, kv, loc);
                return true;
            }
        }
        if (!d.is_var && d.id == oc.rc.mul_id && d.args.size() == 2 &&
            can_prove_pos_pure(oc, d.args[0], depth + 1) && can_prove_pos_pure(oc, d.args[1], depth + 1)) {
            if (try_prove_pos(oc, d.args[0], loc, depth + 1)) {
                uint32_t s0 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                if (try_prove_pos(oc, d.args[1], loc, depth + 1)) {
                    uint32_t s1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                    emit_raw_uvar(OP_LOAD_PROOF, s0);
                    emit_raw_uvar(OP_LOAD_PROOF, s1);
                    emit_apply_stmt(*oc.ord_lt_mul_pos, {d.args[0], d.args[1]});
                    return true;
                }
                throw CompileError("field_simp internal error while proving product positivity", loc);
            }
        }
        if (!d.is_var && d.id == oc.rc.add_id && d.args.size() == 2 &&
            can_prove_pos_pure(oc, d.args[0], depth + 1) && can_prove_pos_pure(oc, d.args[1], depth + 1)) {
            if (try_prove_pos(oc, d.args[0], loc, depth + 1)) {
                uint32_t s0 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                if (try_prove_pos(oc, d.args[1], loc, depth + 1)) {
                    uint32_t s1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                    emit_raw_uvar(OP_LOAD_PROOF, s0);
                    emit_raw_uvar(OP_LOAD_PROOF, s1);
                    emit_pos_add_pos(oc, d.args[0], d.args[1], loc);
                    return true;
                }
                throw CompileError("field_simp internal error while proving sum positivity", loc);
            }
        }
        if (oc.has_field && !d.is_var && d.id == oc.inv_id && d.args.size() == 1) {
            if (try_prove_pos(oc, d.args[0], loc, depth + 1)) {
                emit_apply_stmt(*oc.f_inv_pos, {d.args[0]});
                return true;
            }
        }
        if (oc.has_field && !d.is_var && d.id == oc.div_id && d.args.size() == 2) {
            if (try_prove_pos(oc, d.args[0], loc, depth + 1)) {
                uint32_t s0 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                if (try_prove_pos(oc, d.args[1], loc, depth + 1)) {
                    emit_apply_stmt(*oc.f_inv_pos, {d.args[1]});
                    uint32_t s1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                    emit_raw_uvar(OP_LOAD_PROOF, s0);
                    emit_raw_uvar(OP_LOAD_PROOF, s1);
                    emit_apply_stmt(*oc.ord_lt_mul_pos, {d.args[0], mk_app(oc.inv_id, {d.args[1]})});
                    emit_apply_stmt(*oc.f_div_def, {d.args[0], d.args[1]});
                    emit_apply_stmt(*eq_symm_, {d, mk_app(oc.rc.mul_id, {d.args[0], mk_app(oc.inv_id, {d.args[1]})})});
                    uint32_t seq = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                    uint32_t sp = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                    emit_apply_stmt(*eq_refl_, {z});
                    emit_raw_uvar(OP_LOAD_PROOF, seq);
                    emit_raw_uvar(OP_LOAD_PROOF, sp);
                    emit_apply_stmt(*oc.ord_lt_cong, {z, z, mk_app(oc.rc.mul_id, {d.args[0], mk_app(oc.inv_id, {d.args[1]})}), d});
                    return true;
                }
                throw CompileError("field_simp internal error while proving quotient positivity", loc);
            }
        }
        if (oc.ord_sq_nonneg && !contains_div_inv(oc, d)) {
            std::string dummy;
            if (try_prove_sos_nonneg(oc, d, true, loc, &dummy)) return true;
        }
        return false;
    }

    bool can_prove_pos_pure(const OrderCfg& oc, const ENode& d, int depth = 0) const {
        if (depth > 8) return false;
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode tgt = mk_app(oc.lt_id, {z, d});
        for (const auto& [nm, hi] : hyp_map_) if (hi.expr == tgt) return true;
        for (const auto& [nm, hi] : have_map_) if (hi.expr == tgt) return true;
        int64_t kv = 0;
        {
            ENode cur = d;
            while (!cur.is_var && cur.id == oc.rc.succ_id && cur.args.size() == 1) { kv++; if (kv > 1500) break; cur = cur.args[0]; }
            if (!cur.is_var && cur.id == oc.rc.zero_id && cur.args.empty() && kv > 0 && kv <= 1500) return true;
        }
        if (!d.is_var && d.id == oc.rc.mul_id && d.args.size() == 2) {
            if (can_prove_pos_pure(oc, d.args[0], depth + 1) && can_prove_pos_pure(oc, d.args[1], depth + 1)) return true;
        }
        if (!d.is_var && d.id == oc.rc.add_id && d.args.size() == 2) {
            if (can_prove_pos_pure(oc, d.args[0], depth + 1) && can_prove_pos_pure(oc, d.args[1], depth + 1)) return true;
        }
        if (!d.is_var && d.id == oc.inv_id && d.args.size() == 1) {
            if (can_prove_pos_pure(oc, d.args[0], depth + 1)) return true;
        }
        if (!d.is_var && d.id == oc.div_id && d.args.size() == 2) {
            if (can_prove_pos_pure(oc, d.args[0], depth + 1) && can_prove_pos_pure(oc, d.args[1], depth + 1)) return true;
        }
        if (oc.ord_sq_nonneg && !contains_div_inv(oc, d)) {
            Poly p; SosCert c;
            if (eval_poly_pure(oc.rc, d, p) && try_sos_decompose(poly_to_bpoly(p), true, oc.has_field, c)) return true;
        }
        return false;
    }

    bool can_prove_ne_zero_pure(const OrderCfg& oc, const ENode& d, int depth = 0) const {
        if (depth > 8) return false;
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode t1 = mk_app(oc.ne_id, {d, z}), t2 = mk_app(oc.ne_id, {z, d}), t3 = mk_app(oc.lt_id, {d, z});
        for (const auto& [nm, hi] : hyp_map_) if (hi.expr == t1 || (oc.f_ne_symm && hi.expr == t2) || (oc.f_ne_zero_of_neg && hi.expr == t3)) return true;
        for (const auto& [nm, hi] : have_map_) if (hi.expr == t1 || (oc.f_ne_symm && hi.expr == t2) || (oc.f_ne_zero_of_neg && hi.expr == t3)) return true;
        if (can_prove_pos_pure(oc, d, depth + 1)) return true;
        if (!d.is_var && d.id == oc.rc.mul_id && d.args.size() == 2)
            return can_prove_ne_zero_pure(oc, d.args[0], depth + 1) && can_prove_ne_zero_pure(oc, d.args[1], depth + 1);
        if (oc.f_inv_ne_zero && !d.is_var && d.id == oc.inv_id && d.args.size() == 1)
            return can_prove_ne_zero_pure(oc, d.args[0], depth + 1);
        return false;
    }

    void emit_prove_ne_zero(const OrderCfg& oc, const ENode& d, SrcLoc loc, int depth = 0) {
        ENode z = mk_app(oc.rc.zero_id, {});
        ENode t1 = mk_app(oc.ne_id, {d, z}), t2 = mk_app(oc.ne_id, {z, d}), t3 = mk_app(oc.lt_id, {d, z});
        for (const auto& [nm, hi] : hyp_map_) {
            if (hi.expr == t1) { ENode o; emit_proof_ref(nm, o); return; }
            if (oc.f_ne_symm && hi.expr == t2) { ENode o; emit_proof_ref(nm, o); emit_apply_stmt(*oc.f_ne_symm, {z, d}); return; }
            if (oc.f_ne_zero_of_neg && hi.expr == t3) { ENode o; emit_proof_ref(nm, o); emit_apply_stmt(*oc.f_ne_zero_of_neg, {d}); return; }
        }
        for (const auto& [nm, hi] : have_map_) {
            if (hi.expr == t1) { ENode o; emit_proof_ref(nm, o); return; }
            if (oc.f_ne_symm && hi.expr == t2) { ENode o; emit_proof_ref(nm, o); emit_apply_stmt(*oc.f_ne_symm, {z, d}); return; }
            if (oc.f_ne_zero_of_neg && hi.expr == t3) { ENode o; emit_proof_ref(nm, o); emit_apply_stmt(*oc.f_ne_zero_of_neg, {d}); return; }
        }
        if (can_prove_pos_pure(oc, d, depth + 1)) {
            if (!try_prove_pos(oc, d, loc, depth + 1)) throw CompileError("internal error proving positivity", loc);
            emit_apply_stmt(*oc.f_ne_zero_of_pos, {d});
            return;
        }
        if (!d.is_var && d.id == oc.rc.mul_id && d.args.size() == 2) {
            emit_prove_ne_zero(oc, d.args[0], loc, depth + 1);
            uint32_t s0 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_prove_ne_zero(oc, d.args[1], loc, depth + 1);
            uint32_t s1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_raw_uvar(OP_LOAD_PROOF, s0);
            emit_raw_uvar(OP_LOAD_PROOF, s1);
            emit_apply_stmt(*oc.f_mul_ne_zero, {d.args[0], d.args[1]});
            return;
        }
        if (oc.f_inv_ne_zero && !d.is_var && d.id == oc.inv_id && d.args.size() == 1) {
            emit_prove_ne_zero(oc, d.args[0], loc, depth + 1);
            emit_apply_stmt(*oc.f_inv_ne_zero, {d.args[0]});
            return;
        }
        throw CompileError("field_simp failed: cannot prove denominator " + show_enode(d) + " != 0", loc);
    }

    struct FracPair { ENode num, den; };
    FracPair emit_clear_frac(const OrderCfg& oc, const ENode& e, bool need_pos, SrcLoc loc) {
        ENode one = mk_nat_enode(oc.rc, 1);
        if (!contains_div_inv(oc, e)) {
            emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {e, one}), e, loc);
            return {e, one};
        }
        if (!e.is_var && e.id == oc.inv_id && e.args.size() == 1) {
            ENode b = e.args[0];
            if (need_pos && !can_prove_pos_pure(oc, b))
                throw CompileError("field_simp failed: cannot prove denominator " + show_enode(b) + " > 0 for inequality", loc);
            if (!need_pos && !can_prove_ne_zero_pure(oc, b))
                throw CompileError("field_simp failed: cannot prove denominator " + show_enode(b) + " != 0", loc);
            emit_prove_ne_zero(oc, b, loc);
            emit_apply_stmt(*oc.f_mul_inv_r, {b});
            uint32_t s_bi = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {e, b}), mk_app(oc.rc.mul_id, {b, e}), loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_bi);
            emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {e, b}), mk_app(oc.rc.mul_id, {b, e}), one});
            return {one, b};
        }
        if (!e.is_var && e.id == oc.div_id && e.args.size() == 2) {
            ENode a = e.args[0], b = e.args[1];
            if (need_pos && !can_prove_pos_pure(oc, b))
                throw CompileError("field_simp failed: cannot prove denominator " + show_enode(b) + " > 0 for inequality", loc);
            if (!need_pos && !can_prove_ne_zero_pure(oc, b))
                throw CompileError("field_simp failed: cannot prove denominator " + show_enode(b) + " != 0", loc);
            FracPair fa = emit_clear_frac(oc, a, need_pos, loc);
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            FracPair fb = emit_clear_frac(oc, b, need_pos, loc);
            uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            ENode num = mk_app(oc.rc.mul_id, {fa.num, fb.den});
            ENode den = mk_app(oc.rc.mul_id, {fa.den, fb.num});
            ENode invb = mk_app(oc.inv_id, {b});
            ENode lhs = mk_app(oc.rc.mul_id, {e, den});
            ENode m1 = mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {a, invb}), den});
            ENode m2 = mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {a, invb}), mk_app(oc.rc.mul_id, {fa.den, mk_app(oc.rc.mul_id, {b, fb.den})})});
            ENode m3 = mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {a, fa.den}), mk_app(oc.rc.mul_id, {b, invb})}), fb.den});
            ENode m4 = mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {fa.num, one}), fb.den});
            emit_apply_stmt(*oc.f_div_def, {a, b});
            emit_apply_stmt(*eq_refl_, {den});
            emit_apply_stmt(*oc.rc.cg_mul, {e, mk_app(oc.rc.mul_id, {a, invb}), den, den});
            emit_apply_stmt(*eq_refl_, {fa.den});
            emit_raw_uvar(OP_LOAD_PROOF, s_b);
            emit_apply_stmt(*eq_symm_, {mk_app(oc.rc.mul_id, {b, fb.den}), fb.num});
            emit_apply_stmt(*oc.rc.cg_mul, {fa.den, fa.den, fb.num, mk_app(oc.rc.mul_id, {b, fb.den})});
            uint32_t s_den = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_apply_stmt(*eq_refl_, {mk_app(oc.rc.mul_id, {a, invb})});
            emit_raw_uvar(OP_LOAD_PROOF, s_den);
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {a, invb}), mk_app(oc.rc.mul_id, {a, invb}), den, mk_app(oc.rc.mul_id, {fa.den, mk_app(oc.rc.mul_id, {b, fb.den})})});
            emit_apply_stmt(*eq_trans_, {lhs, m1, m2});
            emit_ring_eq_pair(oc.rc, m2, m3, loc);
            emit_apply_stmt(*eq_trans_, {lhs, m2, m3});
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_prove_ne_zero(oc, b, loc);
            emit_apply_stmt(*oc.f_mul_inv_r, {b});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {a, fa.den}), fa.num, mk_app(oc.rc.mul_id, {b, invb}), one});
            emit_apply_stmt(*eq_refl_, {fb.den});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {a, fa.den}), mk_app(oc.rc.mul_id, {b, invb})}), mk_app(oc.rc.mul_id, {fa.num, one}), fb.den, fb.den});
            emit_apply_stmt(*eq_trans_, {lhs, m3, m4});
            emit_ring_eq_pair(oc.rc, m4, num, loc);
            emit_apply_stmt(*eq_trans_, {lhs, m4, num});
            return {num, den};
        }
        if (!e.is_var && e.id == oc.rc.neg_id && e.args.size() == 1) {
            FracPair fa = emit_clear_frac(oc, e.args[0], need_pos, loc);
            ENode num = mk_app(oc.rc.neg_id, {fa.num});
            ENode lhs = mk_app(oc.rc.mul_id, {e, fa.den});
            ENode mid = mk_app(oc.rc.neg_id, {mk_app(oc.rc.mul_id, {e.args[0], fa.den})});
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_ring_eq_pair(oc.rc, lhs, mid, loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_apply_stmt(*oc.rc.cg_neg, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), fa.num});
            emit_apply_stmt(*eq_trans_, {lhs, mid, num});
            return {num, fa.den};
        }
        if (!e.is_var && (e.id == oc.rc.add_id || e.id == oc.rc.sub_id) && e.args.size() == 2) {
            FracPair fa = emit_clear_frac(oc, e.args[0], need_pos, loc);
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            FracPair fb = emit_clear_frac(oc, e.args[1], need_pos, loc);
            uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            ENode den = mk_app(oc.rc.mul_id, {fa.den, fb.den});
            ENode t1 = mk_app(oc.rc.mul_id, {fa.num, fb.den});
            ENode t2 = mk_app(oc.rc.mul_id, {fb.num, fa.den});
            ENode num = mk_app(e.id, {t1, t2});
            ENode lhs = mk_app(oc.rc.mul_id, {e, den});
            ENode m1 = mk_app(e.id, {mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), fb.den}),
                                     mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {e.args[1], fb.den}), fa.den})});
            emit_ring_eq_pair(oc.rc, lhs, m1, loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_apply_stmt(*eq_refl_, {fb.den});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), fa.num, fb.den, fb.den});
            emit_raw_uvar(OP_LOAD_PROOF, s_b);
            emit_apply_stmt(*eq_refl_, {fa.den});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {e.args[1], fb.den}), fb.num, fa.den, fa.den});
            const StmtInfo* cg_op = (e.id == oc.rc.add_id) ? oc.rc.cg_add : oc.rc.cg_sub;
            emit_apply_stmt(*cg_op, {mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), fb.den}), t1,
                                      mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {e.args[1], fb.den}), fa.den}), t2});
            emit_apply_stmt(*eq_trans_, {lhs, m1, num});
            return {num, den};
        }
        if (!e.is_var && e.id == oc.rc.mul_id && e.args.size() == 2) {
            FracPair fa = emit_clear_frac(oc, e.args[0], need_pos, loc);
            uint32_t s_a = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            FracPair fb = emit_clear_frac(oc, e.args[1], need_pos, loc);
            uint32_t s_b = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            ENode den = mk_app(oc.rc.mul_id, {fa.den, fb.den});
            ENode num = mk_app(oc.rc.mul_id, {fa.num, fb.num});
            ENode lhs = mk_app(oc.rc.mul_id, {e, den});
            ENode m1 = mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), mk_app(oc.rc.mul_id, {e.args[1], fb.den})});
            emit_ring_eq_pair(oc.rc, lhs, m1, loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_a);
            emit_raw_uvar(OP_LOAD_PROOF, s_b);
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {e.args[0], fa.den}), fa.num, mk_app(oc.rc.mul_id, {e.args[1], fb.den}), fb.num});
            emit_apply_stmt(*eq_trans_, {lhs, m1, num});
            return {num, den};
        }
        throw CompileError("field_simp failed: unsupported term containing division/inverse: " + show_enode(e), loc);
    }

    bool can_prove_frac_den_pos(const OrderCfg& oc, const ENode& e, int depth = 0) const {
        if (!contains_div_inv(oc, e)) return true;
        if (depth > 8) return false;
        if (!e.is_var && e.id == oc.inv_id && e.args.size() == 1) return can_prove_pos_pure(oc, e.args[0], depth + 1);
        if (!e.is_var && e.id == oc.div_id && e.args.size() == 2) {
            return can_prove_pos_pure(oc, e.args[1], depth + 1) &&
                   can_prove_frac_den_pos(oc, e.args[0], depth + 1) &&
                   can_prove_frac_den_pos(oc, e.args[1], depth + 1);
        }
        if (!e.is_var && e.id == oc.rc.neg_id && e.args.size() == 1) return can_prove_frac_den_pos(oc, e.args[0], depth + 1);
        if (!e.is_var && (e.id == oc.rc.add_id || e.id == oc.rc.sub_id || e.id == oc.rc.mul_id) && e.args.size() == 2)
            return can_prove_frac_den_pos(oc, e.args[0], depth + 1) && can_prove_frac_den_pos(oc, e.args[1], depth + 1);
        return false;
    }

    void emit_frac_den_pos(const OrderCfg& oc, const ENode& e, const ENode& den, SrcLoc loc) {
        if (try_prove_pos(oc, den, loc)) return;
        if (!e.is_var && e.id == oc.div_id && e.args.size() == 2 && !den.is_var && den.id == oc.rc.mul_id) {
            if (try_prove_pos(oc, den.args[0], loc)) {
                uint32_t s0 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                FracPair fb = emit_clear_frac(oc, e.args[1], true, loc);
                uint32_t s_beq = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                if (!try_prove_pos(oc, e.args[1], loc))
                    throw CompileError("field_simp failed: cannot prove denominator " + show_enode(e.args[1]) + " > 0", loc);
                uint32_t s_bpos = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                emit_frac_den_pos(oc, e.args[1], fb.den, loc);
                uint32_t s_dbpos = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                emit_raw_uvar(OP_LOAD_PROOF, s_bpos);
                emit_raw_uvar(OP_LOAD_PROOF, s_dbpos);
                emit_apply_stmt(*oc.ord_lt_mul_pos, {e.args[1], fb.den});
                uint32_t s_prod = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                ENode z = mk_app(oc.rc.zero_id, {});
                emit_apply_stmt(*eq_refl_, {z});
                emit_raw_uvar(OP_LOAD_PROOF, s_beq);
                emit_raw_uvar(OP_LOAD_PROOF, s_prod);
                emit_apply_stmt(*oc.ord_lt_cong, {z, z, mk_app(oc.rc.mul_id, {e.args[1], fb.den}), fb.num});
                uint32_t s1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                emit_raw_uvar(OP_LOAD_PROOF, s0);
                emit_raw_uvar(OP_LOAD_PROOF, s1);
                emit_apply_stmt(*oc.ord_lt_mul_pos, {den.args[0], fb.num});
                return;
            }
        }
        throw CompileError("field_simp failed: cannot prove cleared denominator " + show_enode(den) + " > 0", loc);
    }

    void emit_frac_den_ne_zero(const OrderCfg& oc, const ENode& e, const ENode& den, SrcLoc loc) {
        if (can_prove_ne_zero_pure(oc, den)) { emit_prove_ne_zero(oc, den, loc); return; }
        (void)e;
        throw CompileError("field_simp failed: cannot prove cleared denominator " + show_enode(den) + " != 0", loc);
    }

    void prove_field_simp(const ENode& goal, SrcLoc loc) {
        OrderCfg oc = detect_order_cfg(loc);
        if (!oc.has_field) {
            throw CompileError("field_simp requires std/algebra/ordered_field.mspec axioms", loc);
        }
        bool is_eq = (!goal.is_var && goal.id == eq_term_idx_);
        bool is_le = (!goal.is_var && goal.id == oc.le_id);
        bool is_lt = (!goal.is_var && goal.id == oc.lt_id);
        if (!is_eq && !is_le && !is_lt)
            throw CompileError("field_simp requires an =, <=, or < goal", loc);
        if (!is_eq) require_order_axioms(oc, loc);

        ENode L = goal.args[0], R = goal.args[1];
        bool need_pos = !is_eq;
        if (need_pos && (!can_prove_frac_den_pos(oc, L) || !can_prove_frac_den_pos(oc, R))) {
            throw CompileError("field_simp failed: inequality denominators must be provably > 0", loc);
        }
        FracPair fl = emit_clear_frac(oc, L, need_pos, loc);
        uint32_t s_l = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        FracPair fr = emit_clear_frac(oc, R, need_pos, loc);
        uint32_t s_r = next_proof_slot_++; emit_raw(OP_STORE_PROOF);

        bool same_den = (fl.den == fr.den);
        ENode D = same_den ? fl.den : mk_app(oc.rc.mul_id, {fl.den, fr.den});
        ENode NL = same_den ? fl.num : mk_app(oc.rc.mul_id, {fl.num, fr.den});
        ENode NR = same_den ? fr.num : mk_app(oc.rc.mul_id, {fr.num, fl.den});
        ENode LD = mk_app(oc.rc.mul_id, {L, D});
        ENode RD = mk_app(oc.rc.mul_id, {R, D});

        uint32_t s_ld = 0, s_rd = 0;
        if (same_den) {
            s_ld = s_l;
            s_rd = s_r;
        } else {
            emit_ring_eq_pair(oc.rc, LD, mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {L, fl.den}), fr.den}), loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_l);
            emit_apply_stmt(*eq_refl_, {fr.den});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {L, fl.den}), fl.num, fr.den, fr.den});
            emit_apply_stmt(*eq_trans_, {LD, mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {L, fl.den}), fr.den}), NL});
            s_ld = next_proof_slot_++; emit_raw(OP_STORE_PROOF);

            emit_ring_eq_pair(oc.rc, RD, mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {R, fr.den}), fl.den}), loc);
            emit_raw_uvar(OP_LOAD_PROOF, s_r);
            emit_apply_stmt(*eq_refl_, {fl.den});
            emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {R, fr.den}), fr.num, fl.den, fl.den});
            emit_apply_stmt(*eq_trans_, {RD, mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {R, fr.den}), fl.den}), NR});
            s_rd = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        }

        if (is_eq) {
            emit_ring_eq_pair(oc.rc, NL, NR, loc);
            uint32_t s_mid = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_raw_uvar(OP_LOAD_PROOF, s_ld);
            emit_raw_uvar(OP_LOAD_PROOF, s_mid);
            emit_apply_stmt(*eq_trans_, {LD, NL, NR});
            emit_raw_uvar(OP_LOAD_PROOF, s_rd);
            emit_apply_stmt(*eq_symm_, {RD, NR});
            emit_apply_stmt(*eq_trans_, {LD, NR, RD});
            uint32_t s_eqd = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            if (same_den) {
                emit_frac_den_ne_zero(oc, L, fl.den, loc);
            } else {
                emit_frac_den_ne_zero(oc, L, fl.den, loc);
                uint32_t s_n1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                emit_frac_den_ne_zero(oc, R, fr.den, loc);
                uint32_t s_n2 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
                emit_raw_uvar(OP_LOAD_PROOF, s_n1);
                emit_raw_uvar(OP_LOAD_PROOF, s_n2);
                emit_apply_stmt(*oc.f_mul_ne_zero, {fl.den, fr.den});
            }
            emit_apply_stmt(*oc.f_mul_inv_r, {D});
            uint32_t s_di = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            ENode invD = mk_app(oc.inv_id, {D});
            ENode one = mk_nat_enode(oc.rc, 1);
            ENode Di = mk_app(oc.rc.mul_id, {D, invD});
            auto emit_cancel_side = [&](const ENode& X) {
                emit_ring_eq_pair(oc.rc, X, mk_app(oc.rc.mul_id, {one, X}), loc);
                emit_raw_uvar(OP_LOAD_PROOF, s_di);
                emit_apply_stmt(*eq_symm_, {Di, one});
                emit_apply_stmt(*eq_refl_, {X});
                emit_apply_stmt(*oc.rc.cg_mul, {one, Di, X, X});
                emit_apply_stmt(*eq_trans_, {X, mk_app(oc.rc.mul_id, {one, X}), mk_app(oc.rc.mul_id, {Di, X})});
                emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {Di, X}), mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {X, D}), invD}), loc);
                emit_apply_stmt(*eq_trans_, {X, mk_app(oc.rc.mul_id, {Di, X}), mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {X, D}), invD})});
            };
            emit_cancel_side(L);
            emit_raw_uvar(OP_LOAD_PROOF, s_eqd);
            emit_apply_stmt(*eq_refl_, {invD});
            emit_apply_stmt(*oc.rc.cg_mul, {LD, RD, invD, invD});
            emit_apply_stmt(*eq_trans_, {L, mk_app(oc.rc.mul_id, {LD, invD}), mk_app(oc.rc.mul_id, {RD, invD})});
            emit_cancel_side(R);
            emit_apply_stmt(*eq_symm_, {R, mk_app(oc.rc.mul_id, {RD, invD})});
            emit_apply_stmt(*eq_trans_, {L, mk_app(oc.rc.mul_id, {RD, invD}), R});
            return;
        }

        ENode z = mk_app(oc.rc.zero_id, {});
        ENode diffN = mk_app(oc.rc.sub_id, {NR, NL});
        std::string err;
        bool ok_num = false;
        ENode num_goal = mk_app(is_lt ? oc.lt_id : oc.le_id, {NL, NR});
        if (try_prove_linarith_core(oc, num_goal, loc, &err)) {
            if (is_lt) emit_apply_stmt(*oc.ord_pos_sub_of_lt, {NL, NR});
            else emit_apply_stmt(*oc.ord_sub_nonneg_of_le, {NL, NR});
            ok_num = true;
        } else {
            ok_num = try_prove_sos_nonneg(oc, diffN, is_lt, loc, &err);
        }
        if (!ok_num) throw CompileError("field_simp cleared denominators, but numerator failed: " + err, loc);
        uint32_t s_num = next_proof_slot_++; emit_raw(OP_STORE_PROOF);

        uint32_t s_dpos = 0;
        if (same_den) {
            emit_frac_den_pos(oc, L, fl.den, loc);
            s_dpos = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        } else {
            emit_frac_den_pos(oc, L, fl.den, loc);
            uint32_t s_p1 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_frac_den_pos(oc, R, fr.den, loc);
            uint32_t s_p2 = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
            emit_raw_uvar(OP_LOAD_PROOF, s_p1);
            emit_raw_uvar(OP_LOAD_PROOF, s_p2);
            emit_apply_stmt(*oc.ord_lt_mul_pos, {fl.den, fr.den});
            s_dpos = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        }
        emit_raw_uvar(OP_LOAD_PROOF, s_dpos);
        emit_apply_stmt(*oc.f_inv_pos, {D});
        ENode invD = mk_app(oc.inv_id, {D});
        if (!is_lt) emit_apply_stmt(*oc.ord_lt_imp_le, {z, invD});
        emit_raw_uvar(OP_LOAD_PROOF, s_num);
        if (is_lt) emit_apply_stmt(*oc.ord_lt_mul_pos, {invD, diffN});
        else emit_apply_stmt(*oc.ord_mul_nonneg, {invD, diffN});
        uint32_t s_scaled = next_proof_slot_++; emit_raw(OP_STORE_PROOF);

        ENode rl_diff = mk_app(oc.rc.sub_id, {R, L});
        emit_raw_uvar(OP_LOAD_PROOF, s_rd);
        emit_apply_stmt(*eq_symm_, {RD, NR});
        emit_raw_uvar(OP_LOAD_PROOF, s_ld);
        emit_apply_stmt(*eq_symm_, {LD, NL});
        emit_apply_stmt(*oc.rc.cg_sub, {NR, RD, NL, LD});
        uint32_t s_dsub = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_apply_stmt(*eq_refl_, {invD});
        emit_raw_uvar(OP_LOAD_PROOF, s_dsub);
        emit_apply_stmt(*oc.rc.cg_mul, {invD, invD, diffN, mk_app(oc.rc.sub_id, {RD, LD})});
        emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {invD, mk_app(oc.rc.sub_id, {RD, LD})}),
                          mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {D, invD}), rl_diff}), loc);
        emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {invD, diffN}),
                                     mk_app(oc.rc.mul_id, {invD, mk_app(oc.rc.sub_id, {RD, LD})}),
                                     mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {D, invD}), rl_diff})});
        uint32_t s_eqA = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_dpos);
        emit_apply_stmt(*oc.f_ne_zero_of_pos, {D});
        emit_apply_stmt(*oc.f_mul_inv_r, {D});
        emit_apply_stmt(*eq_refl_, {rl_diff});
        emit_apply_stmt(*oc.rc.cg_mul, {mk_app(oc.rc.mul_id, {D, invD}), mk_nat_enode(oc.rc, 1), rl_diff, rl_diff});
        emit_ring_eq_pair(oc.rc, mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, 1), rl_diff}), rl_diff, loc);
        emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {D, invD}), rl_diff}),
                                     mk_app(oc.rc.mul_id, {mk_nat_enode(oc.rc, 1), rl_diff}), rl_diff});
        uint32_t s_eqB = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_raw_uvar(OP_LOAD_PROOF, s_eqA);
        emit_raw_uvar(OP_LOAD_PROOF, s_eqB);
        emit_apply_stmt(*eq_trans_, {mk_app(oc.rc.mul_id, {invD, diffN}),
                                     mk_app(oc.rc.mul_id, {mk_app(oc.rc.mul_id, {D, invD}), rl_diff}), rl_diff});
        uint32_t s_eqF = next_proof_slot_++; emit_raw(OP_STORE_PROOF);
        emit_apply_stmt(*eq_refl_, {z});
        emit_raw_uvar(OP_LOAD_PROOF, s_eqF);
        emit_raw_uvar(OP_LOAD_PROOF, s_scaled);
        if (is_lt) {
            emit_apply_stmt(*oc.ord_lt_cong, {z, z, mk_app(oc.rc.mul_id, {invD, diffN}), rl_diff});
            emit_apply_stmt(*oc.ord_lt_of_pos_sub, {L, R});
        } else {
            emit_apply_stmt(*oc.ord_le_cong, {z, z, mk_app(oc.rc.mul_id, {invD, diffN}), rl_diff});
            emit_apply_stmt(*oc.ord_le_of_sub_nonneg, {L, R});
        }
    }
};

ElaboratedProof elaborate_proof(const Program& spec, const Program& /*proof_prog*/,
                                const ProofDeclStub& proof,
                                const std::map<std::string, std::vector<std::array<uint8_t, 32>>>& /*import_hashes*/) {
    std::string short_name = proof.name;
    auto dot = short_name.rfind('.');
    if (dot != std::string::npos) short_name = short_name.substr(dot + 1);
    CompiledSpec cs = compile_spec_to_msp1(spec, short_name);
    Elaborator el(spec, cs, proof);
    return el.run();
}

} // namespace mathlang
