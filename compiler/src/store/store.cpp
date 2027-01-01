#include "mathlang.hpp"
#include "mathv_abi.h"
#include "sha256.hpp"
#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#ifdef _WIN32
#include <process.h>
#else
#include <unistd.h>
#endif
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>

namespace fs = std::filesystem;

namespace mathlang {

static std::string read_text(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open file: " + path);
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}
static std::vector<uint8_t> read_bytes(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open binary file: " + path);
    return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
static void write_bytes(const fs::path& path, const std::vector<uint8_t>& data) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot write: " + path.string());
    f.write(reinterpret_cast<const char*>(data.data()), std::streamsize(data.size()));
}
static void write_text(const fs::path& path, const std::string& data) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot write: " + path.string());
    f << data;
}
static std::string hex32(const uint8_t h[32]) {
    std::array<uint8_t, 32> a{}; std::memcpy(a.data(), h, 32); return Sha256::to_hex(a);
}

static std::string extract_json_string(const std::string& json, const std::string& key) {
    std::string pat = "\"" + key + "\": \"";
    auto p = json.find(pat);
    if (p == std::string::npos) return "";
    p += pat.size();
    auto e = json.find('"', p);
    return (e == std::string::npos) ? "" : json.substr(p, e - p);
}

static std::vector<std::string> extract_json_hex_array(const std::string& json, const std::string& key) {
    std::vector<std::string> out;
    std::string pat = "\"" + key + "\": [";
    auto p = json.find(pat);
    if (p == std::string::npos) return out;
    p += pat.size();
    auto e = json.find(']', p);
    if (e == std::string::npos) return out;
    std::string sub = json.substr(p, e - p);
    size_t i = 0;
    while ((i = sub.find('"', i)) != std::string::npos) {
        auto j = sub.find('"', i + 1);
        if (j == std::string::npos) break;
        out.push_back(sub.substr(i + 1, j - i - 1));
        i = j + 1;
    }
    return out;
}

static fs::path rcpt_path(const fs::path& store_root, const std::string& thm_hex) {
    return store_root / "rcpt" / thm_hex.substr(0, 2) / (thm_hex + ".json");
}

static int run_c11_inproc(
    const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    VerifyReceipt& r, uint8_t ax_out[1024][32], uint8_t dp_out[1024][32]);

static std::vector<std::string> compute_transitive_axioms(
    const fs::path& store_root,
    const std::string& self_thm_hex,
    const std::vector<std::string>& direct_axioms,
    const std::vector<std::string>& direct_deps) {
    std::set<std::string> ax_set(direct_axioms.begin(), direct_axioms.end());
    std::set<std::string> visited;
    std::vector<std::string> queue = direct_deps;
    while (!queue.empty()) {
        std::string dh = queue.back(); queue.pop_back();
        if (dh == self_thm_hex) {
            throw CompileError("CYCLE DETECTED: self-referential proof dependency in store for theorem hash " + self_thm_hex);
        }
        if (visited.count(dh)) continue;
        visited.insert(dh);
        fs::path rp = rcpt_path(store_root, dh);
        if (!fs::exists(rp)) {
            throw CompileError("missing verified dependency receipt in store for theorem hash " + dh);
        }
        std::string rjson = read_text(rp.string());
        if (extract_json_string(rjson, "verdict") != "ACCEPT") {
            throw CompileError("dependency theorem receipt is not ACCEPT: " + dh);
        }
        // Tamper-evident store check: re-hash AND re-verify the cached dependency .mspb/.mpb via libmathv-c!
        std::string d_spec_h = extract_json_string(rjson, "spec_hash");
        std::string d_thm_h  = extract_json_string(rjson, "theorem_hash");
        std::string d_prf_h  = extract_json_string(rjson, "proof_hash");
        if (d_thm_h != dh || d_spec_h.size() != 64 || d_prf_h.size() != 64) {
            throw CompileError("corrupted dependency receipt metadata in store for theorem hash " + dh);
        }
        fs::path d_spec_p = store_root / "spec" / d_spec_h.substr(0, 2) / (d_spec_h + ".mspb");
        fs::path d_mpb_p  = store_root / "mpb" / d_prf_h.substr(0, 2) / (d_prf_h + ".mpb");
        if (!fs::exists(d_spec_p) || !fs::exists(d_mpb_p)) {
            throw CompileError("missing cached .mspb/.mpb artifact in store for dependency " + dh);
        }
        std::vector<uint8_t> d_spec_b = read_bytes(d_spec_p.string());
        std::vector<uint8_t> d_mpb_b  = read_bytes(d_mpb_p.string());
        static uint8_t d_ax[1024][32], d_dp[1024][32];
        VerifyReceipt d_rc;
        if (run_c11_inproc(d_spec_b, d_mpb_b, d_rc, d_ax, d_dp) != MATHV_VERDICT_ACCEPT) {
            throw CompileError("TAMPER DETECTED: cached dependency proof failed libmathv-c re-verification: " + dh);
        }
        if (hex32(d_rc.spec_hash) != d_spec_h || hex32(d_rc.theorem_hash) != d_thm_h || hex32(d_rc.proof_hash) != d_prf_h) {
            throw CompileError("TAMPER DETECTED: cached dependency hash mismatch in store: " + dh);
        }
        std::vector<std::string> live_ax, live_dp;
        for (uint32_t i = 0; i < d_rc.axiom_hashes_len; i++) live_ax.push_back(hex32(d_rc.axiom_hashes[i]));
        for (uint32_t i = 0; i < d_rc.dependency_hashes_len; i++) live_dp.push_back(hex32(d_rc.dependency_hashes[i]));
        if (live_ax != extract_json_hex_array(rjson, "axiom_hashes") ||
            live_dp != extract_json_hex_array(rjson, "dependency_hashes")) {
            throw CompileError("TAMPER DETECTED: cached receipt axiom/dependency list disagrees with verified .mpb: " + dh);
        }
        for (const auto& a : live_ax) ax_set.insert(a);
        for (const auto& nd : live_dp) {
            if (!visited.count(nd)) queue.push_back(nd);
        }
    }
    return std::vector<std::string>(ax_set.begin(), ax_set.end());
}

static const std::set<std::string>& peano_canonical_roots() {
    static const std::set<std::string> s = {
        "6b0e8ac4b85c79902d9e1887c836ec194a416b762f768715d60af508f4cb4f8c",
        "e3a60f09dbcface2bcdcc0f32e55ca6680c1641241d1697661abed44b51fd6db",
        "9bc1777ef8d485285d014405fe7fc26df3a3857e48695173bc4835756b47b84e",
        "b60aa27417364c03ce08152f0bdb2db9c6accf1b66515222239e225470404325",
        "cbc0582ee124923ab3bec63e43cce32bf30dd67bcb0b83f1cadbdbb0c69e8887",
        "748dc693820c7f3166eaa370a650038c648a44629b8f46cd60cc41e78846b1d6",
        "03de9ed66371e0ae0d68f9dd9613877312b3389248878821d4159cf41ad5fc9b",
        "fe361a27e4c1266f63c7b7f463f6e004b39ebda195f2414893c6fb6b6cbfa8e6",
        "b794784c6002d4c508e7c620c6f99d65d05f32f0fc1c84de96800e3d6f6f2728",
        "acd8f2236f022f00cf1bf846081fafaf1661c3d1cc7ef40665160c49fc4418c8",
        "77c6753449322471b2e4f02282661b34461fde742d6c315ec9385a4d50f02119",
        "ba99658d877df6a31ca2868131988a20078f3c0d89b89f81a309863fa538d45f",
        "1f780801f69d2b8a0de8914012e283a2f00ab02a6c0ec553202bf529cbd9dea9",
        "a84090137a42150481a3a4c8ee3734e93d3def703fadc1c9663698c9568a7445",
        "cbe36d551092846d27cfbf2d50ff80963a08bbf0f13d0260fceb0bcc1e3f7613",
        "9e39347d4d9f144311a70b9ff81ab5531c4247625a245d515e9365ce3a4038dc",
        "6bdaf2d212b99724edeaed9a068ee3415871aa2756f67d0ad2dd77c22b91f0b6",
        "265938fb638494ff14c43c56ae3e903b7318c1254d736fe9f60778149b492327",
        "8b49858f045a641804cd62c4fda55f8dc09a922d2e42e22220a2a1bdaac131f2",
        "fc0613006e066eb49d89e343140b1b1b916a88e57ba3c22ced2b98e7d06c64a1",
        "28748c314b57677cc7d9b644cd6d685de7b84ce583561e50086c36daee3ca930",
        "46c3cf8cd9e3fb646d23be64634160c7697246c91301b6856d1150e281b6d017",
        "1c1249269c4cc3210a8eef4a9a635e72b1a25fba503f12c24eb82b4bc66c10a1",
        "cf0fc6da8eb1aee9c9f49cd4937b5c56a6797c6514dbd82d589bfbe4f390ee53",
        "13f38866348f81e179157a0ee3b6b1c882bef7276fe03db420d8f913cfd2dc66",
        "df20d5dde228a977f9d37ade0dfceac69a6b72b2df84ced7608ba46d94227001",
        "1b47ed6db287fa4bfff064dfe1563da0dc20fac26a9717650622a5eff837f5d5",
        "772ff71b791227ffe702e625eac06860159cf40592051c9bd61e623115d0a3fb",
        "7102c8df78aafee9caabcb93562ccb779e9f61d3f72f109db161264efd08e9ef",
        "cc4370b169829e7d43f64b571a348d57526ada7b6b856cf9414f0e98d7029e9f",
        "c2498cb0d4f16ad7382e51de6c5f4d1ffe7694ecbe82db819b52026ec1ae87b3",
        "b057c7c2c8696ebf490bd6834a37d46ce181c1b78d677a887d562309679ecd74"
    };
    return s;
}

static const std::set<std::string>& zfc_canonical_roots() {
    static const std::set<std::string> s = {
        "001eb585653e3f7ebd0c59cd1d12df5d6fa7bc30c2c6786826bc57d085f21774",
        "041976eb8bd53d036e796523cfee1aab87db814e9fcc3b297a2d00ff164d718c",
        "091760648b3f1cee938fc79519b21b8ed4618969f2210b71f7257d356d59ff31",
        "09476bf061f86dbd5fcae7994c5503bf5edddee09bde4c3222ba0305ba2ee8a3",
        "0e260332c73753793fff51942dbf2577b126ade34811f4a2e0d5c13b02149f56",
        "11f9aa3814ee23a4b4e8706ddb783d2278cfee23a583e8b4c3c3c1da00f29f10",
        "161e30d6508ab7f350e63a3a968cb08a45ad4ce2786e2a3b7679f91e679e3f5b",
        "18a652cdcea9a53e46736e98635657f20857726e8d84acd5466d0ee2ff021877",
        "1e8cb4b0ada6926da97ee6f8978edfbb31184943d90fbc96de892d5de0a1024a",
        "246bcdf5475103588902c43e3569648a9db73c1e71d4c0c599af208007bb2ca7",
        "2591d017d5e109011fcc0b529959a67091b48712ac1075e92e2f3fe8b8f2f879",
        "277795d99e6897f3a571ba4c0ac7fdd6818f61de616eedd6bc3eb9b5478eff15",
        "28f3e508efe2f789c8f8a18b737534ed69971ccc61cb84bd221ef778f5e870b9",
        "314fa58e3ececda2b973697bc25884e22dca438311c466cdd85583d7a04594ba",
        "332fc607a1d091342da42fffd4268cfc1b39508c47b1cbc938dbc28926c61beb",
        "3363aff479e3871bc1bc0fa41fbdcb9c84cf7048999ad396240c8cd1e373b943",
        "388a27fbc8b5a0f3cf8f19c371e8018e1fa81372c4d96b550829bc2e4ae712e1",
        "388be3f5535ae1afaf05914bca7ee7e4f2316311bb1581c3480de4ba03f22252",
        "3d9a2937b0396da265e43c08580ab44009f75a678ca975abea287e7ceb77b20b",
        "462f0d4888a5ea96f3b6a8aa6c894a6e54af1d97fb792948f551d193aa57811c",
        "4866149a7caf20850e9afd8e72ff449fb71cf50673f0bb5336993431e847ca79",
        "491ce60598f764a925c456a1677b0f569ff302d834d803d9905715eac559d067",
        "498fbc8e17028ad84e72a7164e91730dce94d867f7a4991087acf2f03b3faac5",
        "49c6c47d3d250cde642d67c9681d6db3a30401efe9096a9c5f66a1ab5b45d20f",
        "4a8dcdafd682022ff4eb074a728c593f1d82a0b5ecf7e1882df815bff5e550bf",
        "4ec5290584109a5e21a978b64fbd6e3e9c253817806633c9b2915ccd2d23384f",
        "51079ae80431baf6950016695e212f293863e82695bc952487bc3dd45d32983f",
        "526ea7bfae21f77c3feb4acaa35b29ea3c5eed581568765cc7acaed06c6c4d16",
        "565b041d5fca10085120a8a237a5bfb03baf7978264cb6fc5045d2b2e7ae35c2",
        "64d88ed9fbb5fe2d1b41d3cf7117e1e09ae773db0753f032b513de0811034f41",
        "6691fa4a9d8020862534946d94fdebb5aab50b0ed2930777cd07f1bcba3257ee",
        "6824440b10b8fc3737a869886d05497bf6ebfea1cb9a9562d11502dc37b19fdf",
        "75523c03b51ee29863dcfb2eab186e99672afd4bca1b02f35d807f963a364969",
        "7872440d73d00c9c84781bbaf101fe69acff5f0e158a45189e2901df51a0bad4",
        "7c149ebdc01b712d6e36fdcdd39a84f593f45d708106513f91f457f1789804a8",
        "7c62ed693e1735021ac526f7e623edef57858dde251f4aa21b611308b3221d3a",
        "7c9b8628ef7f81ec11b6077e4ad8b4430ad0e6bbfcc8591672702b9278dc2213",
        "7f9a3293e2459ad7c39f29f77d7e4f9424ed1c57b5cdd5d5f96fb7f1b8c6d856",
        "82dd758e8c5fea5ce8acdf0e6af729a3b085f35b8d5b99d5bf4ef13032b58be3",
        "86d79d29f11fe559332e18cac38aeba045159005d7d5168a9fb2f354b0f990c3",
        "89b4b48df3472c9a5fe5ca71e4c1951da0dd6f29d61651f31a42c173a11a2b6f",
        "89de0bba859cc72ad1425875649e819a4708169cb5dfec40c3afb5f010d587f9",
        "8b2188d079f94c1dede7192665d2ebb2682a91bd531fdac907af708e2efa077c",
        "941c92df3f3193f72c1a222dc64bc8d2ad3301bcb58bc5f9aa9ae552fc23269e",
        "96cd8fd09bf3abd4dfe3ed6450a88839faa8f887637b06acdf435a1284e7e00f",
        "9d3d025729a2eb36aa07e1d3388b699d8d5d07f3c8ce630c712d6de5239f091c",
        "a0f12af7318ab3602803433399e33e6070ff347290a54191bf0d548ef1ee4151",
        "a120c0cd128b3c9b0c5c498bd68677d94400dd4de5b86dbb72b82651be4cf1fd",
        "a1547779ca6def1f563ef9269e0f092dcedb17d068467e60b350949b69a846b6",
        "a294a1678d02bf5985add1529d192ba6a396049a7ec0df37a37fe0c20459b4b3",
        "a3d203420352bc749266e09a525a45b4858a81e3aaec98bc71a28173162a8d2f",
        "aa1e4ea64599ce7b09de30b4d9f1f7e7ce7070b49b97051c89a399abf08185b6",
        "aa6363d083183f86ed7111a3aea4400076552ba72d226483839d8eee97c7d6e5",
        "af7b0ae98ac66ff1a7ed283e04e6c78239c48419fea4dec67dfcc596d7390efa",
        "b026b373c82a0c2a3e63ecd90d810679b76d0e917684318fb4ef95ff32d98f33",
        "b5dfc4fffab9b24840260a0204a1271350942e5f73db62c3f62eeec1211e45f5",
        "ba298a9bb6b43baee06829de188c542be017a19b236abbc8dab27efd507a8e1e",
        "be2ff5ff06767be20446d993ff60e08c167112263f1d635d84e987225b45aa0d",
        "c29350d5922d9a1a0742e629152ce996b8bdc512696c6cad651a78770d440bd1",
        "ccacdffbd17fafd5f66e83f450a23a99ff186061c1a36a1b58aeeb52adf4f392",
        "cfbf8f0345c52de5413ec19866daf234916226fced0c48158a9f0fadb04599cb",
        "d37ed007a381728f8045b7f37bf01f5c91ab28774a2b34252ce4f90fb865b869",
        "d5e26c379b33e34c5f2509f9c83d0b086958cc4b1643a8450a52e1c15f487e88",
        "d9cec07d07a31652a12968152e03220153f5c4822cd203b47d65e7a118ee1342",
        "dae93698ee2c29293a6dbc9acf1d6e9bb901d27667e1bb688ec81053e28823fc",
        "db5f425b7f83436e9306c91db738946aaec43fd62e2f364d20695449bdeab75b",
        "dbbfbe3376d8d5db60a21458ccd7e54f5e2c020ff1403331127c0c4186a24400",
        "e0845fc13d8c5eea738ad7d0e85ef6a67e76f5b52e03a9a1986ba34808cbebab",
        "e084ecfe271000514a3f8e6fee5be9e19e765e06edc89eb2c8b86cd88b7dbb4a",
        "e0bc222b60aec117414f6ce67be697773c287dfe91f3e576d0595dcb5454a214",
        "e11d9b8a79e4dad20ebd391aba56c1a83d486a64bdeabec7110e425ded526c4b",
        "ecb6ccfe64200606a68ea6dae9a77d276303e377cd0e3fb4b89179cef3e71953",
        "ef106023d27795d4f3bb7ce2e0b79efa6ddef76adb2eafd67fbe1397dda16c58",
        "f79e7e8ee2cabbf57347a5bba9292f92010283894d0cbc47796165a08f61760f",
        "f97564663090afa76ec06544cae47fcb7fa28ecc10db34c435b48b7ce83ea5f3",
        "f9e080a0878b3c14fac4544318e8f0f8db77fd7e88046178bf81ae75f7d7f4cd",
        "fb12bf96cbd9287c198fc694f1d383266653f9ffc710923a0a9b2c24cd2edd85"
    };
    return s;
}

static const std::set<std::string>& parametric_ring_roots() {
    static const std::set<std::string> s = {
        "84c5e56c2ccf6237ca98862b2a826c15ffe3e8d779db1628150c4eaf4fbe3661",
        "dbb544d49fe9b3b6d64b5fec1b8b088015262c08ade606e9c01662fcdd113127",
        "3d35e3b782ea5f640d974d115d0a4d1a7bd04ddd0b56dd509fc0810360760bce",
        "100bafe7d84ad502c33b32c1b2c95a8fae293556d6270580ac872437fb305de5",
        "17d75bfff6fdec50809b30c077f32e741d03197af903cde28be3b5966a06e251",
        "2c8b97b19c49da51eb4e192c1431275eb09a874b2056ddd650b7477a349f274e",
        "984aa994999908b5883166d3014d1e5796c4e2baa41be32791db909d95108584",
        "8ab4fdd975675f9a63ec8814cde324d3455656cc1dca17159c6100505c197cf7",
        "ea49256148dc31cda94c03f6e82f3714e1c1d99d45f3071f55bf7544aa4a0cb0",
        "fc9c8f6539053be3a6c1a6da1d3631c098ecd29c32e8ee8127064e28ce495002",
        "7b58180f64d3658f4341c2e975c7da8b5227b9cbefc9550762fcbc6ee1b21483",
        "b43a707f4a43f2d5cff0f8c36c885889879ebd13e8f5007a3c1a6b5100858f99",
        "aa5b8dd43411f9b952cfda23e7cd65048aa354af21c05e8d3e9df142b557aca0",
        "ba40a16209efd2b5b50ab02c902a0cc1cdf41fa25b6473495b9b9a3d89ac67c1",
        "9acb6094b1fb879d7596e392cf98415cb501bdd735b42bada5c431280404ea5c",
        "6ce4ab3670063a0e99e976c0bf39fa5a7f2ed53b9ff8a2e000f3d912e8fde4f6",
        "51a8025ef806477026d898075aca720290271732516a66cfee4d3b4330f253ce",
        "8fa3bec67403b12b14e99ba2f477e5e0b6ab15868cb77ee32dc33254e4a747bd",
        "846e9a44228ed4ec8abc6ef1de5e5a6c5e5558f961e026c7a58feb6772e69894",
        "64e1df2bb63ebedca4655688b81b1a0ece8047c3ffe81d51acb44fd45b1a04c4",
        "2fc2c1b92c6a580723f508aec948375da679052001cee79f6f6bbb27e81fabf5",
        "82bf6b17d5d82e683c1815641fde637060d3c56f3b12971669ab30c8d32e3fb8",
        "193cbbc3a589aaeb72343150ad4f8966bd038f9520422887057b6cbe7f8d9257",
        "d0469a19612064c3bbb40da07f9ab580a13adf37b449d73261c96cd855067a84",
        "38c61d586f55e30dab4a9f33818141b6de7d86de4311febc1567c3c6c03ba798",
        "9ab363e086a1cef01fb33843eaf80cbbfe224f163863c6150813dc30a0c37888",
        "82608a37c78d76891ba3e75ecd44f52eb10e45ebc885c0447a5d0b564a7e6961"
    };
    return s;
}

TrustClassification classify_trust_tier(const std::vector<std::string>& ax_hashes) {
    const auto& peano = peano_canonical_roots();
    const auto& zfc = zfc_canonical_roots();
    const auto& ring = parametric_ring_roots();
    bool all_peano = true, all_zfc = true, all_ring_or_peano = true;
    std::vector<std::string> unknown;
    for (const auto& h : ax_hashes) {
        bool in_p = peano.count(h) > 0;
        bool in_z = zfc.count(h) > 0;
        bool in_r = ring.count(h) > 0;
        if (!in_p) all_peano = false;
        if (!in_z) all_zfc = false;
        if (!in_p && !in_r) all_ring_or_peano = false;
        if (!in_p && !in_z && !in_r) unknown.push_back(h);
    }
    TrustClassification tc;
    if (all_peano) {
        tc.tier = "CANONICAL (PEANO)";
        tc.short_label = "CANONICAL(PEANO)";
    } else if (all_zfc) {
        tc.tier = "CANONICAL (ZFC)";
        tc.short_label = "CANONICAL(ZFC)";
    } else if (!ax_hashes.empty() && all_ring_or_peano) {
        tc.tier = "PARAMETRIC (RING)";
        tc.short_label = "PARAMETRIC(RING)";
    } else {
        tc.unknown_axioms = unknown;
        tc.tier = "CUSTOM AXIOMS (+" + std::to_string(unknown.size()) + " unknown)";
        std::string list;
        for (size_t i = 0; i < unknown.size(); i++) {
            if (i) list += ", ";
            list += unknown[i];
        }
        tc.short_label = "CUSTOM_AXIOMS(+" + std::to_string(unknown.size()) + " unknown: " + list + ")";
    }
    return tc;
}

static std::string receipt_to_json(
    const VerifyReceipt& r,
    const std::vector<std::string>& direct_ax,
    const std::vector<std::string>& direct_dp,
    const std::vector<std::string>& trans_ax,
    const std::string& rust_status) {
    const auto& trust_src = trans_ax.empty() ? direct_ax : trans_ax;
    TrustClassification tc = classify_trust_tier(trust_src);
    std::ostringstream o;
    o << "{\n";
    o << "  \"verdict\": \"" << (r.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT") << "\",\n";
    o << "  \"error_code\": " << r.error_code << ",\n";
    o << "  \"error_name\": \"" << mathv_error_name(r.error_code) << "\",\n";
    o << "  \"error_offset\": " << r.error_offset << ",\n";
    o << "  \"kernel_abi_version\": " << r.kernel_abi_version << ",\n";
    o << "  \"kernel_c11\": \"" << (r.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT") << "\",\n";
    o << "  \"kernel_rust\": \"" << rust_status << "\",\n";
    o << "  \"spec_hash\": \"" << hex32(r.spec_hash) << "\",\n";
    o << "  \"theorem_hash\": \"" << hex32(r.theorem_hash) << "\",\n";
    o << "  \"proof_hash\": \"" << hex32(r.proof_hash) << "\",\n";
    auto dump_arr = [&](const char* k, const std::vector<std::string>& v) {
        o << "  \"" << k << "\": [";
        for (size_t i = 0; i < v.size(); i++) { if (i) o << ", "; o << "\"" << v[i] << "\""; }
        o << "]";
    };
    dump_arr("axiom_hashes", direct_ax); o << ",\n";
    dump_arr("dependency_hashes", direct_dp); o << ",\n";
    dump_arr("transitive_axiom_hashes", trans_ax); o << ",\n";
    o << "  \"trust_tier\": \"" << tc.tier << "\",\n";
    dump_arr("unknown_axioms", tc.unknown_axioms); o << ",\n";
    o << "  \"step_gas_used\": " << r.step_gas_used << ",\n";
    o << "  \"byte_size\": " << r.byte_size << "\n";
    o << "}\n";
    return o.str();
}

static std::string maybe_cross_check_rust(
    const fs::path& cli_root, const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    const VerifyReceipt& rc_c, bool& out_diverged) {
    out_diverged = false;
#ifdef _WIN32
    fs::path rs_bin = cli_root / "kernel" / "mathv-rs" / "target" / "release" / "mathv-rs.exe";
    if (!fs::exists(rs_bin)) rs_bin = cli_root / "mathv-rs.exe";
#else
    fs::path rs_bin = cli_root / "kernel" / "mathv-rs" / "target" / "release" / "mathv-rs";
    if (!fs::exists(rs_bin)) rs_bin = cli_root / "mathv-rs";
#endif
    if (!fs::exists(rs_bin)) return "PENDING_INSTALL";
    static std::atomic<uint64_t> xc_seq{0};
#ifdef _WIN32
    uint64_t pid = static_cast<uint64_t>(_getpid());
#else
    uint64_t pid = static_cast<uint64_t>(getpid());
#endif
    std::string stem = "mathlang_xc_" + std::to_string(pid) + "_" + std::to_string(++xc_seq);
    fs::path ts = fs::temp_directory_path() / (stem + ".mspb");
    fs::path tm = fs::temp_directory_path() / (stem + ".mpb");
    write_bytes(ts, spec_b); write_bytes(tm, mpb_b);
    fs::path to = fs::temp_directory_path() / (stem + ".json");
    std::string cmd = "\"" + rs_bin.string() + "\" \"" + ts.string() + "\" \"" + tm.string() + "\" --json > \"" + to.string() + "\"";
#ifdef _WIN32
    cmd = "\"" + cmd + "\"";
#endif
    int rc_xc = std::system(cmd.c_str());
    if (rc_xc != 0 && !fs::exists(to)) { out_diverged = true; return "DIVERGED"; }
    std::string rj;
    if (fs::exists(to)) rj = read_text(to.string());
    std::error_code ec;
    fs::remove(ts, ec); fs::remove(tm, ec); fs::remove(to, ec);
    std::string rv = extract_json_string(rj, "verdict");
    if (rv != (rc_c.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")) { out_diverged = true; return "DIVERGED"; }
    if (extract_json_string(rj, "spec_hash") != hex32(rc_c.spec_hash) ||
        extract_json_string(rj, "theorem_hash") != hex32(rc_c.theorem_hash) ||
        extract_json_string(rj, "proof_hash") != hex32(rc_c.proof_hash)) {
        out_diverged = true; return "DIVERGED";
    }
    return rv;
}

static int run_c11_inproc(
    const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    VerifyReceipt& r, uint8_t ax_out[1024][32], uint8_t dp_out[1024][32]) {
    static std::vector<uint8_t> arena(16u * 1024u * 1024u);
    VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
    std::memset(&r, 0, sizeof(r));
    r.axiom_hashes = ax_out; r.axiom_hashes_cap = 1024;
    r.dependency_hashes = dp_out; r.dependency_hashes_cap = 1024;
    return mathv_verify(spec_b.data(), spec_b.size(), mpb_b.data(), mpb_b.size(),
                        0u, &lim, arena.data(), arena.size(), &r);
}

static void update_alias(const fs::path& ml_root, const std::string& name, const std::string& thm_hex) {
    fs::path ap = ml_root / "aliases.json";
    std::map<std::string, std::string> m;
    if (fs::exists(ap)) {
        std::string txt = read_text(ap.string());
        size_t i = 0;
        while ((i = txt.find('"', i)) != std::string::npos) {
            auto j = txt.find('"', i + 1); if (j == std::string::npos) break;
            std::string k = txt.substr(i + 1, j - i - 1);
            auto c = txt.find(':', j + 1); if (c == std::string::npos) break;
            auto q1 = txt.find('"', c + 1); if (q1 == std::string::npos) break;
            auto q2 = txt.find('"', q1 + 1); if (q2 == std::string::npos) break;
            m[k] = txt.substr(q1 + 1, q2 - q1 - 1);
            i = q2 + 1;
        }
    }
    m[name] = thm_hex;
    std::ostringstream o; o << "{\n";
    bool first = true;
    for (const auto& [k, v] : m) {
        if (!first) o << ",\n";
        first = false;
        o << "  \"" << k << "\": \"" << v << "\"";
    }
    o << "\n}\n";
    write_text(ap, o.str());
}

static fs::path resolve_import_path(const std::string& imp, const fs::path& cur_dir, const std::string& cli_root, const char* ext) {
    // Direct string path (e.g. "std/core/logic.mspec")
    std::vector<fs::path> cands;
    if (imp.find('/') != std::string::npos || imp.find('\\') != std::string::npos ||
        (imp.size() >= 5 && imp.find('.') != std::string::npos && (imp.ends_with(".mspec") || imp.ends_with(".math")))) {
        cands.push_back(cur_dir / imp);
        cands.push_back(fs::path(cli_root) / imp);
    } else {
        std::string rel = imp;
        std::replace(rel.begin(), rel.end(), '.', '/');
        rel += ext;
        cands.push_back(cur_dir / rel);
        cands.push_back(fs::path(cli_root) / rel);
    }
    for (const auto& c : cands) {
        if (fs::exists(c)) return fs::canonical(c);
    }
    throw CompileError("cannot resolve import '" + imp + "'");
}

static void load_spec_rec(const fs::path& path, const std::string& cli_root,
                          std::set<std::string>& visited, std::set<std::string>& in_stack, Program& merged) {
    std::string key = fs::canonical(path).string();
    if (in_stack.count(key)) {
        throw CompileError("circular spec import cycle detected involving '" + path.filename().string() + "'");
    }
    if (visited.count(key)) return;
    in_stack.insert(key);
    std::string txt = read_text(key);
    fs::path dir = fs::path(key).parent_path();
    // Pre-scan import directives anywhere in the spec (including single-line specs!)
    // so circular import cycles and inherited notations are caught BEFORE parsing this body.
    {
        size_t pos = 0;
        while (pos < txt.size()) {
            if (txt[pos] == '/' && pos + 1 < txt.size() && txt[pos + 1] == '/') {
                while (pos < txt.size() && txt[pos] != '\n') pos++;
                continue;
            }
            auto p = txt.find("import", pos);
            if (p == std::string::npos) break;
            bool wb_l = (p == 0 || (!std::isalnum((unsigned char)txt[p - 1]) && txt[p - 1] != '_'));
            size_t after = p + 6;
            bool wb_r = (after < txt.size() && std::isspace((unsigned char)txt[after]));
            if (!wb_l || !wb_r) { pos = p + 1; continue; }
            while (after < txt.size() && std::isspace((unsigned char)txt[after])) after++;
            if (after < txt.size() && txt[after] == '"') {
                size_t q2 = txt.find('"', after + 1);
                if (q2 != std::string::npos) {
                    std::string imp = txt.substr(after + 1, q2 - (after + 1));
                    load_spec_rec(resolve_import_path(imp, dir, cli_root, ".mspec"), cli_root, visited, in_stack, merged);
                    pos = q2 + 1;
                    continue;
                }
            }
            pos = p + 6;
        }
    }
    in_stack.erase(key);
    visited.insert(key);
    Program cur = parse_source_with_notations(txt, true, merged.notations);
    merged.module_name = cur.module_name;
    for (const auto& x : cur.sorts) merged.sorts.push_back(x);
    for (const auto& x : cur.notations) merged.notations.push_back(x);
    for (const auto& x : cur.terms) merged.terms.push_back(x);
    for (const auto& x : cur.defs) merged.defs.push_back(x);
    for (const auto& x : cur.axioms) merged.axioms.push_back(x);
    for (const auto& x : cur.theorems) merged.theorems.push_back(x);
}

Program load_spec_with_imports(const std::string& path, const std::string& cli_root) {
    Program merged; merged.is_spec = true;
    std::set<std::string> visited, in_stack;
    load_spec_rec(fs::path(path), cli_root, visited, in_stack, merged);
    return merged;
}

static void load_math_rec(const fs::path& path, const std::string& cli_root,
                          std::vector<NotationDecl> inherited,
                          std::set<std::string>& visited, Program& merged) {
    std::string key = fs::canonical(path).string();
    if (visited.count(key)) return;
    visited.insert(key);
    std::string txt = read_text(key);
    // Pre-scan any `.mspec` import lines to inherit math notations before parsing proof blocks!
    fs::path dir = fs::path(key).parent_path();
    std::istringstream iss(txt);
    std::string line;
    std::vector<std::string> math_imps;
    while (std::getline(iss, line)) {
        size_t s = line.find_first_not_of(" \t");
        if (s == std::string::npos) continue;
        if (line.compare(s, 7, "import ") == 0) {
            size_t q1 = line.find('"', s + 7);
            if (q1 != std::string::npos) {
                size_t q2 = line.find('"', q1 + 1);
                if (q2 != std::string::npos) {
                    std::string target = line.substr(q1 + 1, q2 - q1 - 1);
                    if (target.ends_with(".mspec")) {
                        Program sp = load_spec_with_imports(resolve_import_path(target, dir, cli_root, ".mspec").string(), cli_root);
                        for (const auto& nd : sp.notations) {
                            bool dup = false;
                            for (const auto& ex : inherited) if (ex.fixity == nd.fixity && ex.symbol == nd.symbol && ex.close_symbol == nd.close_symbol) { dup = true; break; }
                            if (!dup) inherited.push_back(nd);
                        }
                    } else if (target.ends_with(".math")) {
                        math_imps.push_back(target);
                    }
                }
            }
        }
    }
    for (const auto& imp : math_imps) {
        load_math_rec(resolve_import_path(imp, dir, cli_root, ".math"), cli_root, inherited, visited, merged);
    }
    Program raw = parse_source_with_notations(txt, false, inherited);
    for (const auto& x : raw.structs) merged.structs.push_back(x);
    for (const auto& x : raw.funcs) merged.funcs.push_back(x);
    for (const auto& x : raw.proofs) merged.proofs.push_back(x);
}

Program load_math_with_imports(const std::string& path, const std::string& cli_root,
                               const std::vector<NotationDecl>& inherited) {
    Program merged; merged.is_spec = false;
    std::set<std::string> visited;
    load_math_rec(fs::path(path), cli_root, inherited, visited, merged);
    return merged;
}

static std::string json_esc_s(const std::string& s) {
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

static std::string utc_now_iso() {
    auto now = std::chrono::system_clock::now();
    std::time_t t = std::chrono::system_clock::to_time_t(now);
    std::tm tm_buf{};
#ifdef _WIN32
    gmtime_s(&tm_buf, &t);
#else
    gmtime_r(&t, &tm_buf);
#endif
    char buf[32];
    std::strftime(buf, sizeof(buf), "%Y-%m-%dT%H:%M:%SZ", &tm_buf);
    return std::string(buf);
}

// Strict minimal JSON string/object parser for reviews.lock.json (no external deps)
struct ReviewEntry {
    std::string state;
    std::string theorem_name;
    std::string spec_hash;
    std::string theorem_hash;
    std::string proof_hash;
    std::string reviewer;
    std::string reviewed_at;
    std::string note;
};

static void j_skip_ws(const std::string& s, size_t& i) {
    while (i < s.size() && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n')) i++;
}
static std::string j_parse_str(const std::string& s, size_t& i) {
    j_skip_ws(s, i);
    if (i >= s.size() || s[i] != '"') throw CompileError("expected JSON string in reviews.lock.json");
    i++;
    std::string out;
    while (i < s.size()) {
        char c = s[i++];
        if (c == '"') return out;
        if (c == '\\' && i < s.size()) {
            char e = s[i++];
            if (e == '"') out.push_back('"');
            else if (e == '\\') out.push_back('\\');
            else if (e == '/') out.push_back('/');
            else if (e == 'n') out.push_back('\n');
            else if (e == 'r') out.push_back('\r');
            else if (e == 't') out.push_back('\t');
            else if (e == 'u' && i + 4 <= s.size()) {
                unsigned code = 0;
                for (int k = 0; k < 4; k++) {
                    char h = s[i + k];
                    code <<= 4;
                    if (h >= '0' && h <= '9') code |= unsigned(h - '0');
                    else if (h >= 'a' && h <= 'f') code |= unsigned(h - 'a' + 10);
                    else if (h >= 'A' && h <= 'F') code |= unsigned(h - 'A' + 10);
                }
                i += 4;
                if (code < 0x80) out.push_back(char(code));
                else out.push_back('?');
            } else out.push_back(e);
        } else out.push_back(c);
    }
    throw CompileError("unterminated JSON string in reviews.lock.json");
}
static void j_skip_val(const std::string& s, size_t& i) {
    j_skip_ws(s, i);
    if (i >= s.size()) return;
    if (s[i] == '"') { (void)j_parse_str(s, i); return; }
    if (s[i] == '{' || s[i] == '[') {
        char open = s[i++], close = (open == '{') ? '}' : ']';
        int d = 1;
        while (i < s.size() && d > 0) {
            if (s[i] == '"') { (void)j_parse_str(s, i); continue; }
            if (s[i] == open) d++;
            else if (s[i] == close) d--;
            i++;
        }
        return;
    }
    while (i < s.size() && s[i] != ',' && s[i] != '}' && s[i] != ']' && !std::isspace((unsigned char)s[i])) i++;
}

static std::map<std::string, ReviewEntry> load_review_lock(const std::string& lock_path) {
    std::map<std::string, ReviewEntry> out;
    if (lock_path.empty() || !fs::exists(lock_path)) return out;
    std::string txt = read_text(lock_path);
    size_t i = 0; j_skip_ws(txt, i);
    if (i >= txt.size() || txt[i] != '{') throw CompileError("invalid reviews.lock.json (expected object)");
    i++;
    while (i < txt.size()) {
        j_skip_ws(txt, i);
        if (i < txt.size() && txt[i] == '}') { i++; break; }
        std::string k = j_parse_str(txt, i);
        j_skip_ws(txt, i);
        if (i >= txt.size() || txt[i] != ':') throw CompileError("expected ':' in reviews.lock.json");
        i++;
        j_skip_ws(txt, i);
        if (k == "entries" && i < txt.size() && txt[i] == '{') {
            i++;
            while (i < txt.size()) {
                j_skip_ws(txt, i);
                if (i < txt.size() && txt[i] == '}') { i++; break; }
                std::string ek = j_parse_str(txt, i);
                j_skip_ws(txt, i);
                if (i >= txt.size() || txt[i] != ':') throw CompileError("expected ':' in entries");
                i++; j_skip_ws(txt, i);
                if (i >= txt.size() || txt[i] != '{') throw CompileError("expected entry object in reviews.lock.json");
                i++;
                ReviewEntry re;
                while (i < txt.size()) {
                    j_skip_ws(txt, i);
                    if (i < txt.size() && txt[i] == '}') { i++; break; }
                    std::string fk = j_parse_str(txt, i);
                    j_skip_ws(txt, i);
                    if (i >= txt.size() || txt[i] != ':') throw CompileError("expected ':' in review entry");
                    i++; j_skip_ws(txt, i);
                    if (i < txt.size() && txt[i] == '"') {
                        std::string fv = j_parse_str(txt, i);
                        if (fk == "state") re.state = fv;
                        else if (fk == "theorem_name") re.theorem_name = fv;
                        else if (fk == "spec_hash") re.spec_hash = fv;
                        else if (fk == "theorem_hash") re.theorem_hash = fv;
                        else if (fk == "proof_hash") re.proof_hash = fv;
                        else if (fk == "reviewer") re.reviewer = fv;
                        else if (fk == "reviewed_at") re.reviewed_at = fv;
                        else if (fk == "note") re.note = fv;
                    } else j_skip_val(txt, i);
                    j_skip_ws(txt, i);
                    if (i < txt.size() && txt[i] == ',') i++;
                }
                out[ek] = std::move(re);
                j_skip_ws(txt, i);
                if (i < txt.size() && txt[i] == ',') i++;
            }
        } else {
            j_skip_val(txt, i);
        }
        j_skip_ws(txt, i);
        if (i < txt.size() && txt[i] == ',') i++;
    }
    return out;
}

static void save_review_lock(const std::string& lock_path, const std::map<std::string, ReviewEntry>& entries) {
    std::ostringstream o;
    o << "{\n  \"schema_version\": 1,\n  \"entries\": {";
    if (!entries.empty()) {
        o << "\n";
        bool first = true;
        for (const auto& [k, re] : entries) {
            if (!first) o << ",\n";
            first = false;
            o << "    \"" << json_esc_s(k) << "\": {\n"
              << "      \"state\": \"" << json_esc_s(re.state) << "\",\n"
              << "      \"theorem_name\": \"" << json_esc_s(re.theorem_name) << "\",\n"
              << "      \"spec_hash\": \"" << json_esc_s(re.spec_hash) << "\",\n"
              << "      \"theorem_hash\": \"" << json_esc_s(re.theorem_hash) << "\",\n"
              << "      \"proof_hash\": \"" << json_esc_s(re.proof_hash) << "\",\n"
              << "      \"reviewer\": \"" << json_esc_s(re.reviewer) << "\",\n"
              << "      \"reviewed_at\": \"" << json_esc_s(re.reviewed_at) << "\",\n"
              << "      \"note\": \"" << json_esc_s(re.note) << "\"\n"
              << "    }";
        }
        o << "\n  ";
    }
    o << "}\n}\n";
    fs::path p(lock_path);
    if (p.has_parent_path()) fs::create_directories(p.parent_path());
    write_text(p, o.str());
}

ReviewStatus resolve_review_status(const std::string& spec_hash,
                                   const std::string& theorem_hash,
                                   const std::string& proof_hash,
                                   const std::string& theorem_name,
                                   const std::string& lock_path) {
    ReviewStatus rs;
    rs.state = "MACHINE_PROVED_UNREAD";
    std::string lp = lock_path;
    if (lp.empty() && fs::exists("reviews.lock.json")) lp = "reviews.lock.json";
    if (lp.empty() || !fs::exists(lp)) return rs;
    auto entries = load_review_lock(lp);
    auto it = entries.find(theorem_hash);
    if (it != entries.end()) {
        const auto& re = it->second;
        if (re.state == "HUMAN_REVIEWED") {
            std::vector<std::string> mm;
            if (re.spec_hash != spec_hash) mm.push_back("spec_hash");
            if (re.theorem_hash != theorem_hash) mm.push_back("theorem_hash");
            if (re.proof_hash != proof_hash) mm.push_back("proof_hash");
            if (mm.empty()) {
                rs.state = "HUMAN_REVIEWED";
                rs.reviewer = re.reviewer;
                rs.reviewed_at = re.reviewed_at;
                rs.note = re.note;
            } else {
                rs.state = "MACHINE_PROVED_UNREAD";
                rs.demoted_from = "HUMAN_REVIEWED";
                rs.mismatch_fields = std::move(mm);
                rs.reviewer = re.reviewer;
                rs.reviewed_at = re.reviewed_at;
            }
        }
        return rs;
    }
    // Check if the same named theorem was previously HUMAN_REVIEWED under a different theorem_hash
    if (!theorem_name.empty()) {
        std::string short_nm = theorem_name;
        auto dot = short_nm.rfind('.');
        if (dot != std::string::npos) short_nm = short_nm.substr(dot + 1);
        for (const auto& [k, re] : entries) {
            if (re.state != "HUMAN_REVIEWED" || re.theorem_name.empty()) continue;
            std::string rshort = re.theorem_name;
            auto rd = rshort.rfind('.');
            if (rd != std::string::npos) rshort = rshort.substr(rd + 1);
            if (re.theorem_name == theorem_name || rshort == short_nm) {
                rs.state = "MACHINE_PROVED_UNREAD";
                rs.demoted_from = "HUMAN_REVIEWED";
                if (re.spec_hash != spec_hash) rs.mismatch_fields.push_back("spec_hash");
                rs.mismatch_fields.push_back("theorem_hash");
                if (re.proof_hash != proof_hash) rs.mismatch_fields.push_back("proof_hash");
                rs.reviewer = re.reviewer;
                rs.reviewed_at = re.reviewed_at;
                return rs;
            }
        }
    }
    return rs;
}

static std::string enrich_spine_json(const std::string& raw_spine,
                                     uint64_t step_gas_used,
                                     const std::vector<std::string>& trans_ax,
                                     const TrustClassification& tc,
                                     const ReviewStatus& rs) {
    size_t close = raw_spine.rfind('}');
    if (close == std::string::npos) return raw_spine;
    std::ostringstream o;
    o << raw_spine.substr(0, close) << ",\n";
    o << "  \"step_gas_used\": " << step_gas_used << ",\n";
    o << "  \"transitive_axioms\": [";
    for (size_t i = 0; i < trans_ax.size(); i++) { if (i) o << ", "; o << "\"" << trans_ax[i] << "\""; }
    o << "],\n";
    o << "  \"trust_tier\": \"" << json_esc_s(tc.tier) << "\",\n";
    o << "  \"unknown_axioms\": [";
    for (size_t i = 0; i < tc.unknown_axioms.size(); i++) { if (i) o << ", "; o << "\"" << tc.unknown_axioms[i] << "\""; }
    o << "],\n";
    o << "  \"review_state\": \"" << json_esc_s(rs.state) << "\",\n";
    o << "  \"demoted_from\": \"" << json_esc_s(rs.demoted_from) << "\",\n";
    o << "  \"mismatch_fields\": [";
    for (size_t i = 0; i < rs.mismatch_fields.size(); i++) { if (i) o << ", "; o << "\"" << rs.mismatch_fields[i] << "\""; }
    o << "],\n";
    o << "  \"reviewer\": \"" << json_esc_s(rs.reviewer) << "\",\n";
    o << "  \"reviewed_at\": \"" << json_esc_s(rs.reviewed_at) << "\",\n";
    o << "  \"review_note\": \"" << json_esc_s(rs.note) << "\"\n";
    o << "}\n";
    return o.str();
}

int cmd_check_file(const std::string& math_path, const std::string& spec_path,
                   const std::string& ml_dir, bool as_json, const std::string& cli_root) {
    Program spec = load_spec_with_imports(spec_path, cli_root);
    typecheck_program(spec);
    Program pprog = parse_source_with_notations(read_text(math_path), false, spec.notations);
    if (pprog.proofs.empty()) throw CompileError("no proof declarations found in " + math_path);
    // Copy notations from spec into proof prog awareness only via passing spec to elaborator
    fs::path ml_root(ml_dir);
    fs::path store_root = ml_root / "store";
    int overall = 0;

    for (const auto& pr : pprog.proofs) {
        ElaboratedProof ep = elaborate_proof(spec, pprog, pr);
        static uint8_t ax_out[1024][32], dp_out[1024][32];
        VerifyReceipt r;
        int verdict = run_c11_inproc(ep.msp1_bytes, ep.mpb1_bytes, r, ax_out, dp_out);
        bool diverged = false;
        std::string rs_status = maybe_cross_check_rust(fs::path(cli_root), ep.msp1_bytes, ep.mpb1_bytes, r, diverged);
        if (diverged) { std::cerr << "KERNEL DIVERGENCE on " << pr.name << "\n"; return 5; }
        if (verdict != MATHV_VERDICT_ACCEPT) {
            std::cerr << "REJECT " << pr.name << ": " << mathv_error_name(r.error_code)
                      << " at offset " << r.error_offset << "\n";
            return 4;
        }
        std::vector<std::string> dax, ddp;
        for (uint32_t i = 0; i < r.axiom_hashes_len; i++) dax.push_back(hex32(r.axiom_hashes[i]));
        for (uint32_t i = 0; i < r.dependency_hashes_len; i++) ddp.push_back(hex32(r.dependency_hashes[i]));

        // Compute transitive axiom closure strictly inside the store from verified dependency receipts!
        std::string shx = hex32(r.spec_hash), thx = hex32(r.theorem_hash), phx = hex32(r.proof_hash);
        std::vector<std::string> tax = compute_transitive_axioms(store_root, thx, dax, ddp);

        // Persist immutable content-addressed artifacts ONLY after ACCEPT + acyclic verified deps
        write_bytes(store_root / "spec" / shx.substr(0, 2) / (shx + ".mspb"), ep.msp1_bytes);
        write_bytes(store_root / "mpb" / phx.substr(0, 2) / (phx + ".mpb"), ep.mpb1_bytes);
        std::string rjson = receipt_to_json(r, dax, ddp, tax, rs_status);
        // Never overwrite an already-verified immutable receipt for the same theorem hash
        if (!fs::exists(rcpt_path(store_root, thx))) {
            write_text(rcpt_path(store_root, thx), rjson);
        }
        update_alias(ml_root, pr.name, thx);
        // Persist compiled Proof Spine (mutable prose metadata, separate from immutable .mpb/.mspb/rcpt)
        if (!ep.spine_json.empty()) {
            TrustClassification tc_s = classify_trust_tier(tax);
            ReviewStatus rv_s = resolve_review_status(shx, thx, phx, pr.name, "");
            std::string enriched = enrich_spine_json(ep.spine_json, r.step_gas_used, tax, tc_s, rv_s);
            write_text(store_root / "spine" / phx.substr(0, 2) / (phx + ".spine.json"), enriched);
        }

        if (as_json) std::cout << rjson;
        else {
            TrustClassification tc = classify_trust_tier(tax);
            std::cout << "ACCEPT " << pr.name
                      << " | C11: ACCEPT | Rust: " << rs_status
                      << " | trust=" << tc.short_label
                      << " | thm=" << thx.substr(0, 12)
                      << " | direct_ax=" << dax.size()
                      << " | direct_deps=" << ddp.size()
                      << " | trans_ax=" << tax.size()
                      << " | gas=" << r.step_gas_used
                      << " | bytes=" << r.byte_size
                      << " (raw=" << ep.raw_proof_bytes_no_dag
                      << ", store=" << ep.store_expr_count
                      << ", load=" << ep.load_expr_count << ")\n";
        }
    }
    return overall;
}

int cmd_spine(const std::string& math_path, const std::string& spec_path,
              const std::string& target_thm, const std::string& out_path,
              const std::string& store_dir, const std::string& lock_path,
              const std::string& cli_root) {
    Program spec = load_spec_with_imports(spec_path, cli_root);
    typecheck_program(spec);
    Program pprog = parse_source_with_notations(read_text(math_path), false, spec.notations);
    if (pprog.proofs.empty()) throw CompileError("no proof declarations found in " + math_path);

    std::string tgt_short = target_thm;
    auto tdot = tgt_short.rfind('.');
    if (tdot != std::string::npos) tgt_short = tgt_short.substr(tdot + 1);

    // Optional store lookup for transitive axioms; track in-session proofs as fallback
    std::map<std::string, std::pair<std::vector<std::string>, std::vector<std::string>>> session_map;
    bool use_disk_store = !store_dir.empty() && fs::exists(fs::path(store_dir) / "store");
    fs::path store_root = fs::path(store_dir) / "store";

    std::vector<std::string> emitted;
    for (const auto& pr : pprog.proofs) {
        std::string pshort = pr.name;
        auto pd = pshort.rfind('.');
        if (pd != std::string::npos) pshort = pshort.substr(pd + 1);
        ElaboratedProof ep = elaborate_proof(spec, pprog, pr);
        static uint8_t ax_out[1024][32], dp_out[1024][32];
        VerifyReceipt r;
        int verdict = run_c11_inproc(ep.msp1_bytes, ep.mpb1_bytes, r, ax_out, dp_out);
        if (verdict != MATHV_VERDICT_ACCEPT) {
            throw CompileError("REJECT " + pr.name + ": " + mathv_error_name(r.error_code) + " at offset " + std::to_string(r.error_offset));
        }
        std::vector<std::string> dax, ddp;
        for (uint32_t i = 0; i < r.axiom_hashes_len; i++) dax.push_back(hex32(r.axiom_hashes[i]));
        for (uint32_t i = 0; i < r.dependency_hashes_len; i++) ddp.push_back(hex32(r.dependency_hashes[i]));
        std::string shx = hex32(r.spec_hash), thx = hex32(r.theorem_hash), phx = hex32(r.proof_hash);
        session_map[thx] = {dax, ddp};

        bool want = target_thm.empty() || pr.name == target_thm || pshort == tgt_short;
        if (!want) continue;

        std::vector<std::string> tax;
        if (use_disk_store) {
            try { tax = compute_transitive_axioms(store_root, thx, dax, ddp); }
            catch (...) { tax.clear(); }
        }
        if (tax.empty()) {
            std::set<std::string> ax_s(dax.begin(), dax.end());
            std::set<std::string> vis;
            std::vector<std::string> q = ddp;
            while (!q.empty()) {
                std::string dh = q.back(); q.pop_back();
                if (vis.count(dh)) continue;
                vis.insert(dh);
                auto sit = session_map.find(dh);
                if (sit != session_map.end()) {
                    for (const auto& a : sit->second.first) ax_s.insert(a);
                    for (const auto& nd : sit->second.second) if (!vis.count(nd)) q.push_back(nd);
                } else if (use_disk_store && fs::exists(rcpt_path(store_root, dh))) {
                    std::string rj = read_text(rcpt_path(store_root, dh).string());
                    for (const auto& a : extract_json_hex_array(rj, "axiom_hashes")) ax_s.insert(a);
                    for (const auto& nd : extract_json_hex_array(rj, "dependency_hashes")) if (!vis.count(nd)) q.push_back(nd);
                }
            }
            tax.assign(ax_s.begin(), ax_s.end());
        }
        TrustClassification tc = classify_trust_tier(tax);
        ReviewStatus rv = resolve_review_status(shx, thx, phx, pr.name, lock_path);
        emitted.push_back(enrich_spine_json(ep.spine_json, r.step_gas_used, tax, tc, rv));
    }
    if (emitted.empty()) throw CompileError("target theorem '" + target_thm + "' not found in " + math_path);

    std::string final_out;
    if (emitted.size() == 1) {
        final_out = emitted[0];
    } else {
        std::ostringstream o;
        o << "[\n";
        for (size_t i = 0; i < emitted.size(); i++) {
            if (i) o << ",\n";
            o << emitted[i];
        }
        o << "]\n";
        final_out = o.str();
    }
    if (!out_path.empty()) write_text(fs::path(out_path), final_out);
    else std::cout << final_out;
    return 0;
}

static std::string review_status_json(const std::string& thm_name,
                                      const std::string& shx,
                                      const std::string& thx,
                                      const std::string& phx,
                                      const ReviewStatus& rs) {
    std::ostringstream o;
    o << "{\n"
      << "  \"theorem_name\": \"" << json_esc_s(thm_name) << "\",\n"
      << "  \"spec_hash\": \"" << shx << "\",\n"
      << "  \"theorem_hash\": \"" << thx << "\",\n"
      << "  \"proof_hash\": \"" << phx << "\",\n"
      << "  \"review_state\": \"" << json_esc_s(rs.state) << "\",\n"
      << "  \"demoted_from\": \"" << json_esc_s(rs.demoted_from) << "\",\n"
      << "  \"mismatch_fields\": [";
    for (size_t i = 0; i < rs.mismatch_fields.size(); i++) {
        if (i) o << ", ";
        o << "\"" << rs.mismatch_fields[i] << "\"";
    }
    o << "],\n"
      << "  \"reviewer\": \"" << json_esc_s(rs.reviewer) << "\",\n"
      << "  \"reviewed_at\": \"" << json_esc_s(rs.reviewed_at) << "\",\n"
      << "  \"note\": \"" << json_esc_s(rs.note) << "\"\n"
      << "}\n";
    return o.str();
}

int cmd_review(const std::string& subcmd, const std::string& target_path,
               const std::string& lock_path, const std::string& reviewer,
               const std::string& note, const std::string& target_thm,
               bool as_json, const std::string& cli_root) {
    if (subcmd != "status" && subcmd != "approve") {
        throw CompileError("unknown review subcommand '" + subcmd + "' (expected status|approve)");
    }
    std::string lp = lock_path.empty() ? "reviews.lock.json" : lock_path;
    struct TargetItem { std::string name, shx, thx, phx; };
    std::vector<TargetItem> items;

    fs::path tp(target_path);
    if (fs::is_directory(tp)) {
        fs::path man_p = tp / "manifest.json";
        if (!fs::exists(man_p)) throw CompileError("bundle directory missing manifest.json: " + man_p.string());
        std::string man_txt = read_text(man_p.string());
        auto tpos = man_txt.find("\"theorems\"");
        if (tpos == std::string::npos) throw CompileError("manifest missing theorems array");
        auto lb = man_txt.find('[', tpos);
        auto rb = (lb != std::string::npos) ? man_txt.find(']', lb) : std::string::npos;
        size_t i = (lb == std::string::npos) ? std::string::npos : lb + 1;
        while (i != std::string::npos && i < rb) {
            auto ob = man_txt.find('{', i); if (ob == std::string::npos || ob >= rb) break;
            auto cb = man_txt.find('}', ob); if (cb == std::string::npos || cb >= rb) break;
            std::string obj = man_txt.substr(ob, cb - ob + 1);
            std::string nm = extract_json_string(obj, "name");
            std::string spf = extract_json_string(obj, "spec_file");
            std::string mpf = extract_json_string(obj, "proof_file");
            if ((target_thm.empty() || nm == target_thm) && !spf.empty() && !mpf.empty()) {
                std::vector<uint8_t> spb = read_bytes((tp / spf).string());
                std::vector<uint8_t> mpb = read_bytes((tp / mpf).string());
                static uint8_t ax_out[1024][32], dp_out[1024][32];
                VerifyReceipt r;
                if (run_c11_inproc(spb, mpb, r, ax_out, dp_out) != MATHV_VERDICT_ACCEPT) {
                    throw CompileError("cannot review/approve rejected proof '" + nm + "': " + mathv_error_name(r.error_code));
                }
                bool div = false;
                (void)maybe_cross_check_rust(fs::path(cli_root), spb, mpb, r, div);
                if (div) throw CompileError("kernel divergence on '" + nm + "'");
                items.push_back({nm, hex32(r.spec_hash), hex32(r.theorem_hash), hex32(r.proof_hash)});
            }
            i = cb + 1;
        }
    } else {
        std::string rj = read_text(tp.string());
        if (extract_json_string(rj, "verdict") != "ACCEPT") {
            throw CompileError("receipt verdict is not ACCEPT: " + target_path);
        }
        std::string shx = extract_json_string(rj, "spec_hash");
        std::string thx = extract_json_string(rj, "theorem_hash");
        std::string phx = extract_json_string(rj, "proof_hash");
        std::string nm = target_thm.empty() ? extract_json_string(rj, "theorem_name") : target_thm;
        if (shx.size() != 64 || thx.size() != 64 || phx.size() != 64) {
            throw CompileError("receipt missing valid 64-hex spec_hash/theorem_hash/proof_hash");
        }
        items.push_back({nm, shx, thx, phx});
    }
    if (items.empty()) throw CompileError("no matching verified proofs found at " + target_path);

    if (subcmd == "approve") {
        if (reviewer.empty()) throw CompileError("math review approve requires --reviewer <name>");
        auto entries = load_review_lock(lp);
        std::string ts = utc_now_iso();
        for (const auto& it : items) {
            ReviewEntry re;
            re.state = "HUMAN_REVIEWED";
            re.theorem_name = it.name;
            re.spec_hash = it.shx;
            re.theorem_hash = it.thx;
            re.proof_hash = it.phx;
            re.reviewer = reviewer;
            re.reviewed_at = ts;
            re.note = note;
            entries[it.thx] = std::move(re);
        }
        save_review_lock(lp, entries);
        if (as_json) {
            ReviewStatus rs = {"HUMAN_REVIEWED", "", {}, reviewer, ts, note};
            std::cout << review_status_json(items[0].name, items[0].shx, items[0].thx, items[0].phx, rs);
        } else {
            for (const auto& it : items) {
                std::cout << "APPROVED HUMAN_REVIEWED " << (it.name.empty() ? it.thx.substr(0, 12) : it.name)
                          << " | thm=" << it.thx.substr(0, 12)
                          << " | reviewer=" << reviewer
                          << " | lock=" << lp << "\n";
            }
        }
        return 0;
    }

    // status
    if (as_json) {
        if (items.size() == 1) {
            ReviewStatus rs = resolve_review_status(items[0].shx, items[0].thx, items[0].phx, items[0].name, lp);
            std::cout << review_status_json(items[0].name, items[0].shx, items[0].thx, items[0].phx, rs);
        } else {
            std::cout << "[\n";
            for (size_t i = 0; i < items.size(); i++) {
                if (i) std::cout << ",\n";
                ReviewStatus rs = resolve_review_status(items[i].shx, items[i].thx, items[i].phx, items[i].name, lp);
                std::cout << review_status_json(items[i].name, items[i].shx, items[i].thx, items[i].phx, rs);
            }
            std::cout << "]\n";
        }
    } else {
        for (const auto& it : items) {
            ReviewStatus rs = resolve_review_status(it.shx, it.thx, it.phx, it.name, lp);
            std::cout << rs.state << " " << (it.name.empty() ? it.thx.substr(0, 12) : it.name)
                      << " | thm=" << it.thx.substr(0, 12);
            if (!rs.demoted_from.empty()) {
                std::cout << " | DEMOTED_FROM=" << rs.demoted_from << " (changed:";
                for (size_t k = 0; k < rs.mismatch_fields.size(); k++) std::cout << (k ? "," : " ") << rs.mismatch_fields[k];
                std::cout << ")";
            } else if (!rs.reviewer.empty()) {
                std::cout << " | reviewer=" << rs.reviewer;
            }
            std::cout << "\n";
        }
    }
    return 0;
}

int cmd_verify_direct(const std::string& spec_path, const std::string& mpb_path,
                      bool as_json, const std::string& cli_root) {
    std::vector<uint8_t> spec_b;
    if (spec_path.size() >= 6 && spec_path.compare(spec_path.size() - 6, 6, ".mspec") == 0) {
        Program sp = load_spec_with_imports(spec_path, cli_root);
        typecheck_program(sp);
        spec_b = compile_spec_to_msp1(sp).msp1_bytes;
    } else {
        spec_b = read_bytes(spec_path);
    }
    std::vector<uint8_t> mpb_b = read_bytes(mpb_path);
    static uint8_t ax_out[1024][32], dp_out[1024][32];
    VerifyReceipt r;
    int verdict = run_c11_inproc(spec_b, mpb_b, r, ax_out, dp_out);
    bool diverged = false;
    std::string rs_status = maybe_cross_check_rust(fs::path(cli_root), spec_b, mpb_b, r, diverged);
    if (diverged) { std::cerr << "KERNEL DIVERGENCE!\n"; return 5; }
    std::vector<std::string> dax, ddp;
    for (uint32_t i = 0; i < r.axiom_hashes_len; i++) dax.push_back(hex32(r.axiom_hashes[i]));
    for (uint32_t i = 0; i < r.dependency_hashes_len; i++) ddp.push_back(hex32(r.dependency_hashes[i]));
    if (as_json) std::cout << receipt_to_json(r, dax, ddp, {}, rs_status);
    else {
        TrustClassification tc = classify_trust_tier(dax);
        std::cout << (verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")
                  << " (" << mathv_error_name(r.error_code) << ") offset=" << r.error_offset
                  << " | C11: " << (verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")
                  << " | Rust: " << rs_status
                  << " | trust=" << tc.short_label
                  << " | gas=" << r.step_gas_used << " | bytes=" << r.byte_size << "\n";
    }
    return (verdict == MATHV_VERDICT_ACCEPT) ? 0 : 4;
}

} // namespace mathlang
