#include "mathlang.hpp"
#include "sha256.hpp"
#include <cstdint>
#include <map>
#include <vector>

namespace mathlang {

static void put_u16le(std::vector<uint8_t>& b, uint16_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
}
static void put_u32le(std::vector<uint8_t>& b, uint32_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
    b.push_back(uint8_t(v >> 16)); b.push_back(uint8_t(v >> 24));
}
static void put_u64le(std::vector<uint8_t>& b, uint64_t v) {
    put_u32le(b, uint32_t(v)); put_u32le(b, uint32_t(v >> 32));
}
static void put_uvar(std::vector<uint8_t>& b, uint64_t v) {
    do {
        uint8_t byte = uint8_t(v & 0x7Fu);
        v >>= 7;
        if (v > 0) byte |= 0x80u;
        b.push_back(byte);
    } while (v > 0);
}
static void put_lp(std::vector<uint8_t>& b, const std::string& s) {
    put_uvar(b, s.size());
    b.insert(b.end(), s.begin(), s.end());
}
static void sha_u64le(Sha256& sh, uint64_t v) {
    uint8_t b[8];
    for (int i = 0; i < 8; i++) b[i] = uint8_t(v >> (i * 8));
    sh.update(b, 8);
}

struct BinderEnc {
    uint8_t is_bound = 0;
    uint32_t sort_idx = 0;
    int8_t slot = -1;
    uint64_t dep_mask = 0;
};

static std::vector<BinderEnc> encode_binders(
    const std::vector<FormalBinder>& raw,
    const std::map<std::string, uint32_t>& sort_idx,
    std::map<std::string, uint32_t>& out_env,
    uint32_t& out_bound_count,
    uint64_t& out_bound_mask,
    SrcLoc loc) {
    std::vector<BinderEnc> enc;
    std::map<std::string, uint8_t> slot_by_name;
    uint32_t bcnt = 0;
    uint64_t bmask = 0;
    for (size_t i = 0; i < raw.size(); i++) {
        const auto& r = raw[i];
        auto sit = sort_idx.find(r.sort);
        if (sit == sort_idx.end())
            throw CompileError("unknown sort '" + r.sort + "' in binder '" + r.name + "'", loc);
        BinderEnc b; b.is_bound = r.is_bound ? 1 : 0; b.sort_idx = sit->second;
        if (r.is_bound) {
            if (bcnt >= 64) throw CompileError("too many bound variables (max 64)", loc);
            b.slot = int8_t(bcnt);
            slot_by_name[r.name] = uint8_t(bcnt);
            bmask |= (1ULL << bcnt);
            bcnt++;
        } else {
            uint64_t dm = 0;
            for (const auto& dn : r.deps) {
                auto dit = slot_by_name.find(dn);
                if (dit == slot_by_name.end())
                    throw CompileError("dep var '" + dn + "' must be an earlier bound var", loc);
                dm |= (1ULL << dit->second);
            }
            b.dep_mask = dm;
        }
        out_env[r.name] = uint32_t(i);
        enc.push_back(b);
    }
    out_bound_count = bcnt;
    out_bound_mask = bmask;
    return enc;
}

static void emit_expr_bin_and_hash(
    const FExprPtr& e,
    const std::map<std::string, uint32_t>& env,
    const std::map<std::string, uint32_t>& sort_idx,
    const std::map<std::string, uint32_t>& term_idx,
    const std::map<std::string, std::array<uint8_t, 32>>& term_hashes,
    std::vector<uint8_t>& bin,
    Sha256* sh,
    const std::map<std::string, std::string>& binder_term_map,
    uint32_t cur_bound_dummy_idx,
    const std::vector<std::pair<std::string, uint32_t>>& extra_bound_vars,
    std::vector<uint32_t>& /*out_dummy_sorts*/) {
    if (e->kind == FormalExpr::Var) {
        // Resolve local binder first; otherwise allow zero-arg term/def constant (e.g. `zero`).
        for (size_t i = extra_bound_vars.size(); i > 0; i--) {
            if (extra_bound_vars[i-1].first == e->name) {
                uint32_t vi = extra_bound_vars[i-1].second;
                bin.push_back(0x00); put_uvar(bin, vi);
                if (sh) { sh->update_u8(0x00); sh->update_u32le(vi); }
                return;
            }
        }
        auto eit = env.find(e->name);
        if (eit != env.end()) {
            uint32_t vi = eit->second;
            bin.push_back(0x00); put_uvar(bin, vi);
            if (sh) { sh->update_u8(0x00); sh->update_u32le(vi); }
            return;
        }
        auto tit = term_idx.find(e->name);
        if (tit != term_idx.end()) {
            bin.push_back(0x01); put_uvar(bin, tit->second); put_uvar(bin, 0);
            if (sh) { sh->update_u8(0x01); sh->update(term_hashes.at(e->name).data(), 32); sh->update_u32le(0); }
            return;
        }
        throw CompileError("unbound variable '" + e->name + "' in formal expression", e->loc);
    }
    if (e->kind == FormalExpr::IntConst) {
        auto zit = term_idx.find("zero"), sit = term_idx.find("succ");
        if (zit == term_idx.end() || sit == term_idx.end())
            throw CompileError("integer constant '" + e->name + "' requires terms 'zero' and 'succ' in spec", e->loc);
        uint64_t n = 0;
        for (char c : e->name) {
            if (c == '_') continue;
            if (c < '0' || c > '9') throw CompileError("bad integer constant in spec", e->loc);
            if (n > (UINT64_MAX - 9ULL) / 10ULL) throw CompileError("integer constant overflow in spec", e->loc);
            n = n * 10 + uint64_t(c - '0');
        }
        uint32_t zidx = zit->second, sidx = sit->second;
        auto zhash = term_hashes.at("zero"), shash = term_hashes.at("succ");
        auto b0it = term_idx.find("bit0"), b1it = term_idx.find("bit1");
        if (n > 10 && b0it != term_idx.end() && b1it != term_idx.end()) {
            uint32_t b0idx = b0it->second, b1idx = b1it->second;
            auto b0hash = term_hashes.at("bit0"), b1hash = term_hashes.at("bit1");
            auto emit_bin = [&](auto& self_fn, uint64_t v) -> void {
                if (v == 0) {
                    bin.push_back(0x01); put_uvar(bin, zidx); put_uvar(bin, 0);
                    if (sh) { sh->update_u8(0x01); sh->update(zhash.data(), 32); sh->update_u32le(0); }
                } else if (v == 1) {
                    bin.push_back(0x01); put_uvar(bin, sidx); put_uvar(bin, 1);
                    if (sh) { sh->update_u8(0x01); sh->update(shash.data(), 32); sh->update_u32le(1); }
                    bin.push_back(0x01); put_uvar(bin, zidx); put_uvar(bin, 0);
                    if (sh) { sh->update_u8(0x01); sh->update(zhash.data(), 32); sh->update_u32le(0); }
                } else {
                    uint32_t tidx = (v & 1ULL) ? b1idx : b0idx;
                    const auto& th = (v & 1ULL) ? b1hash : b0hash;
                    bin.push_back(0x01); put_uvar(bin, tidx); put_uvar(bin, 1);
                    if (sh) { sh->update_u8(0x01); sh->update(th.data(), 32); sh->update_u32le(1); }
                    self_fn(self_fn, v >> 1);
                }
            };
            emit_bin(emit_bin, n);
            return;
        }
        if (n > 1024) throw CompileError("formal integer literal too large for succ^n(zero) expansion", e->loc);
        for (uint64_t k = 0; k < n; k++) {
            bin.push_back(0x01); put_uvar(bin, sidx); put_uvar(bin, 1);
            if (sh) { sh->update_u8(0x01); sh->update(shash.data(), 32); sh->update_u32le(1); }
        }
        bin.push_back(0x01); put_uvar(bin, zidx); put_uvar(bin, 0);
        if (sh) { sh->update_u8(0x01); sh->update(zhash.data(), 32); sh->update_u32le(0); }
        return;
    }
    if (e->kind == FormalExpr::BinderApp) {
        auto tit = term_idx.find(e->name);
        if (tit == term_idx.end()) throw CompileError("unknown binder term '" + e->name + "'", e->loc);
        auto svit = sort_idx.find(e->var_sort);
        if (svit == sort_idx.end()) throw CompileError("unknown binder sort '" + e->var_sort + "'", e->loc);
        // Bound var inside spec statement must already be in env (or extra_bound_vars from DEF dummy)
        uint32_t bv_idx = 0;
        bool found = false;
        for (size_t i = extra_bound_vars.size(); i > 0; i--) {
            if (extra_bound_vars[i-1].first == e->var_name) { bv_idx = extra_bound_vars[i-1].second; found = true; break; }
        }
        if (!found) {
            auto eit = env.find(e->var_name);
            if (eit == env.end()) {
                throw CompileError("quantified variable '" + e->var_name + "' must be declared as a bound binder or def dummy in canonical MSP1", e->loc);
            }
            bv_idx = eit->second;
        }
        (void)binder_term_map; (void)cur_bound_dummy_idx;
        bin.push_back(0x01); put_uvar(bin, tit->second); put_uvar(bin, 2);
        bin.push_back(0x00); put_uvar(bin, bv_idx);
        if (sh) {
            sh->update_u8(0x01); sh->update(term_hashes.at(e->name).data(), 32); sh->update_u32le(2);
            sh->update_u8(0x00); sh->update_u32le(bv_idx);
        }
        std::vector<uint32_t> unused;
        emit_expr_bin_and_hash(e->args[0], env, sort_idx, term_idx, term_hashes, bin, sh,
                               binder_term_map, cur_bound_dummy_idx, extra_bound_vars, unused);
        return;
    }
    auto tit = term_idx.find(e->name);
    if (tit == term_idx.end()) throw CompileError("unknown term/def '" + e->name + "' in formal expression", e->loc);
    bin.push_back(0x01); put_uvar(bin, tit->second); put_uvar(bin, e->args.size());
    if (sh) {
        sh->update_u8(0x01); sh->update(term_hashes.at(e->name).data(), 32); sh->update_u32le(uint32_t(e->args.size()));
    }
    std::vector<uint32_t> unused;
    for (const auto& a : e->args) {
        emit_expr_bin_and_hash(a, env, sort_idx, term_idx, term_hashes, bin, sh,
                               binder_term_map, cur_bound_dummy_idx, extra_bound_vars, unused);
    }
}

static void sha_binders_bin(Sha256& sh, const std::vector<BinderEnc>& bs,
                            const std::vector<std::array<uint8_t, 32>>& sort_hash_vec) {
    sh.update_u32le(uint32_t(bs.size()));
    for (const auto& b : bs) {
        sh.update_u8(b.is_bound);
        sh.update(sort_hash_vec[b.sort_idx].data(), 32);
        sha_u64le(sh, b.dep_mask);
    }
}

static void put_binders_bin(std::vector<uint8_t>& bin, const std::vector<BinderEnc>& bs) {
    put_uvar(bin, bs.size());
    for (const auto& b : bs) {
        bin.push_back(b.is_bound);
        put_uvar(bin, b.sort_idx);
        put_u64le(bin, b.dep_mask);
    }
}

CompiledSpec compile_spec_to_msp1(const Program& spec, const std::string& target_thm_name) {
    CompiledSpec out;
    std::vector<uint8_t> body;
    std::vector<std::array<uint8_t, 32>> sort_hash_vec;
    std::map<std::string, std::string> binder_term_map;

    uint32_t total_decls = uint32_t(spec.sorts.size() + spec.terms.size() + spec.defs.size() +
                                    spec.axioms.size() + spec.theorems.size());
    put_uvar(body, total_decls);

    // 1. Sorts
    for (const auto& s : spec.sorts) {
        uint32_t idx = uint32_t(sort_hash_vec.size());
        body.push_back(1); body.push_back(s.flags); put_lp(body, s.name);
        Sha256 sh; sh.update_tag("SORT"); sh.update_u8(s.flags); sh.update_lp(s.name);
        auto d = sh.finalize();
        sort_hash_vec.push_back(d);
        out.sort_idx[s.name] = idx;
        out.sort_hashes[s.name] = d;
        out.entries.push_back({"SORT", s.name, Sha256::to_hex(d)});
    }

    // Track bound parameter deps for terms/defs so `ret_deps` stays canonical 0 unless explicitly needed.
    uint32_t next_term = 0;
    // 2. Primitive terms
    for (const auto& t : spec.terms) {
        auto rsit = out.sort_idx.find(t.ret_sort);
        if (rsit == out.sort_idx.end()) throw CompileError("unknown sort '" + t.ret_sort + "'", t.loc);
        std::map<std::string, uint32_t> env;
        uint32_t bcnt = 0; uint64_t bmask = 0;
        auto bs = encode_binders(t.params, out.sort_idx, env, bcnt, bmask, t.loc);
        uint64_t rdeps = 0;
        body.push_back(2); put_uvar(body, rsit->second); put_u64le(body, rdeps);
        put_binders_bin(body, bs); put_lp(body, t.name);
        Sha256 sh; sh.update_tag("TERM");
        sh.update(sort_hash_vec[rsit->second].data(), 32); sha_u64le(sh, rdeps);
        sha_binders_bin(sh, bs, sort_hash_vec); sh.update_lp(t.name);
        auto d = sh.finalize();
        out.term_idx[t.name] = next_term++;
        out.term_hashes[t.name] = d;
        out.entries.push_back({"TERM", t.name, Sha256::to_hex(d)});
    }

    // 3. Conservative defs (strictly zero presentation metadata!)
    for (const auto& df : spec.defs) {
        auto rsit = out.sort_idx.find(df.ret_sort);
        if (rsit == out.sort_idx.end()) throw CompileError("unknown sort '" + df.ret_sort + "'", df.loc);
        std::map<std::string, uint32_t> env;
        uint32_t bcnt = 0; uint64_t bmask = 0;
        auto bs = encode_binders(df.params, out.sort_idx, env, bcnt, bmask, df.loc);
        std::vector<uint32_t> dsorts;
        std::vector<std::pair<std::string, uint32_t>> extra_b;
        for (size_t j = 0; j < df.dummies.size(); j++) {
            auto dsit = out.sort_idx.find(df.dummies[j].sort);
            if (dsit == out.sort_idx.end()) throw CompileError("unknown dummy sort '" + df.dummies[j].sort + "'", df.loc);
            dsorts.push_back(dsit->second);
            extra_b.push_back({df.dummies[j].name, uint32_t(bs.size() + j)});
        }
        uint64_t rdeps = 0;
        body.push_back(3); put_uvar(body, rsit->second); put_u64le(body, rdeps);
        put_binders_bin(body, bs);
        put_uvar(body, dsorts.size());
        for (uint32_t ds : dsorts) put_uvar(body, ds);
        Sha256 sh; sh.update_tag("DEFF");
        sh.update(sort_hash_vec[rsit->second].data(), 32); sha_u64le(sh, rdeps);
        sha_binders_bin(sh, bs, sort_hash_vec);
        sh.update_u32le(uint32_t(dsorts.size()));
        for (uint32_t ds : dsorts) sh.update(sort_hash_vec[ds].data(), 32);
        std::vector<uint32_t> unused;
        emit_expr_bin_and_hash(df.body, env, out.sort_idx, out.term_idx, out.term_hashes,
                               body, &sh, binder_term_map, bcnt, extra_b, unused);
        auto d = sh.finalize();
        out.term_idx[df.name] = next_term++;
        out.term_hashes[df.name] = d;
        out.entries.push_back({"DEF", df.name, Sha256::to_hex(d)});
    }

    // 4. Axioms, 5. Import Theorems, 6. Target Theorem (MUST be last!)
    uint32_t next_stmt = 0;
    auto emit_stmt = [&](const SpecStmt& st, uint8_t kind) {
        std::map<std::string, uint32_t> env;
        uint32_t bcnt = 0; uint64_t bmask = 0;
        auto bs = encode_binders(st.binders, out.sort_idx, env, bcnt, bmask, st.loc);
        body.push_back(kind);
        put_binders_bin(body, bs);
        put_uvar(body, st.hyps.size());
        Sha256 sh; sh.update_tag(kind == 4 ? "AXIO" : "THRM");
        sha_binders_bin(sh, bs, sort_hash_vec);
        sh.update_u32le(uint32_t(st.hyps.size()));
        std::vector<uint32_t> unused;
        for (const auto& h : st.hyps) {
            emit_expr_bin_and_hash(h.second, env, out.sort_idx, out.term_idx, out.term_hashes,
                                   body, &sh, binder_term_map, bcnt, {}, unused);
        }
        emit_expr_bin_and_hash(st.concl, env, out.sort_idx, out.term_idx, out.term_hashes,
                               body, &sh, binder_term_map, bcnt, {}, unused);
        auto d = sh.finalize();
        out.stmt_idx[st.name] = next_stmt++;
        if (kind == 4) {
            out.axiom_hashes[st.name] = d;
            out.entries.push_back({"AXIOM", st.name, Sha256::to_hex(d)});
        } else {
            out.thm_hashes[st.name] = d;
            out.entries.push_back({"THEOREM", st.name, Sha256::to_hex(d)});
        }
    };

    for (const auto& ax : spec.axioms) emit_stmt(ax, 4);

    // Order theorems so target_thm_name (or last theorem if empty) is strictly last as kind=6
    int tgt_pos = -1;
    if (!target_thm_name.empty()) {
        for (size_t i = 0; i < spec.theorems.size(); i++) {
            if (spec.theorems[i].name == target_thm_name) { tgt_pos = int(i); break; }
        }
        if (tgt_pos < 0) throw CompileError("target theorem '" + target_thm_name + "' not found in spec");
    } else if (!spec.theorems.empty()) {
        tgt_pos = int(spec.theorems.size()) - 1;
    }
    for (size_t i = 0; i < spec.theorems.size(); i++) {
        if (int(i) == tgt_pos) continue;
        emit_stmt(spec.theorems[i], 5);
    }
    if (tgt_pos >= 0) emit_stmt(spec.theorems[size_t(tgt_pos)], 6);

    // Frame MSP1 header
    out.msp1_bytes.clear();
    out.msp1_bytes.insert(out.msp1_bytes.end(), {'M','S','P','1'});
    put_u16le(out.msp1_bytes, 1);
    put_u16le(out.msp1_bytes, 0);
    put_u32le(out.msp1_bytes, uint32_t(12 + body.size()));
    out.msp1_bytes.insert(out.msp1_bytes.end(), body.begin(), body.end());

    // EXACT same spec_hash formula as frozen libmathv-c!
    Sha256 sh; sh.update_tag("SPEC");
    sh.update(out.msp1_bytes.data(), out.msp1_bytes.size());
    out.spec_hash = sh.finalize();
    out.spec_hash_hex = Sha256::to_hex(out.spec_hash);
    return out;
}

} // namespace mathlang
