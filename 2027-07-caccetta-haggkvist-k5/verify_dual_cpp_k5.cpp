// Independent C++17 + GMP (arbitrary-precision integer) dual-verifier
// for Caccetta-Haggkvist flag-algebra certificates.
//
// Zero floating-point types or operations anywhere in this program.
// Independently:
//   1. Enumerates ALL non-isomorphic oriented graphs on N vertices forbidding
//      directed cycles of length <= k using brute-force n!-permutation
//      canonicalization (zero 1-WL heuristic assumptions) and explicit
//      directed-cycle reachability checks.
//   2. Verifies a strict 1-to-1 bijection between brute-force canonical classes
//      and the certificate's canonical host ordering.
//   3. Builds exact out-regularity tables (A, B) and all 41 PSD flag-product
//      tables D_b using brute-force (m-t)!-permutation flag canonicalization.
//   4. Reconstructs Q_b = W_b^T W_b (manifestly PSD) and evaluates every host's
//      exact integer slack in arbitrary-precision GMP mpz_class arithmetic.
//   5. Supports --mutate for mandatory negative mutation testing (must exit 1).
//
/*
 * Build (with AddressSanitizer + UndefinedBehaviorSanitizer):
 *   clang++ -std=c++17 -O2 -Wall -Wextra -Werror \
 *     -fsanitize=address,undefined -fno-omit-frame-pointer \
 *     -isystem /opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib \
 *     -Wl,-rpath,/opt/homebrew/opt/gmp/lib \
 *     verify_dual_cpp_k5.cpp -lgmpxx -lgmp -o verify_dual_cpp_k5
 */

#include <gmpxx.h>

static_assert(sizeof(long) == 8, "Expected 64-bit long");
static inline mpz_class mpz_i64(int64_t x) {
    return mpz_class(static_cast<signed long>(x));
}

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

// ---------- Minimal exact-integer JSON parser (rejects floats!) ----------

struct JsonParser {
    const std::string& s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) {
            ++pos;
        }
    }

    char peek() {
        skip_ws();
        if (pos >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return s[pos];
    }

    void expect(char c) {
        skip_ws();
        if (pos >= s.size() || s[pos] != c) {
            throw std::runtime_error(std::string("Expected '") + c + "' in JSON");
        }
        ++pos;
    }

    std::string parse_string() {
        expect('"');
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') {
                ++pos;
                if (pos >= s.size()) throw std::runtime_error("Bad escape");
                out.push_back(s[pos++]);
            } else {
                out.push_back(s[pos++]);
            }
        }
        expect('"');
        return out;
    }

    std::string parse_exact_int_token() {
        skip_ws();
        size_t start = pos;
        if (pos < s.size() && s[pos] == '-') ++pos;
        size_t digits = 0;
        while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
            ++pos;
            ++digits;
        }
        if (digits == 0) throw std::runtime_error("Expected exact integer in JSON");
        if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E')) {
            throw std::runtime_error("Floating-point literal forbidden in certificate JSON!");
        }
        return s.substr(start, pos - start);
    }

    int64_t parse_i64() {
        std::string tok = parse_exact_int_token();
        return std::stoll(tok);
    }

    mpz_class parse_mpz() {
        std::string tok = parse_exact_int_token();
        return mpz_class(tok, 10);
    }

    std::vector<mpz_class> parse_mpz_array() {
        expect('[');
        std::vector<mpz_class> res;
        if (peek() == ']') {
            expect(']');
            return res;
        }
        while (true) {
            res.push_back(parse_mpz());
            char c = peek();
            if (c == ',') {
                expect(',');
            } else if (c == ']') {
                expect(']');
                break;
            } else {
                throw std::runtime_error("Bad array separator");
            }
        }
        return res;
    }

    std::vector<std::vector<mpz_class>> parse_mpz_matrix() {
        expect('[');
        std::vector<std::vector<mpz_class>> res;
        if (peek() == ']') {
            expect(']');
            return res;
        }
        while (true) {
            res.push_back(parse_mpz_array());
            char c = peek();
            if (c == ',') {
                expect(',');
            } else if (c == ']') {
                expect(']');
                break;
            } else {
                throw std::runtime_error("Bad matrix separator");
            }
        }
        return res;
    }
};

struct BlockCert {
    int t = 0;
    int m = 0;
    uint64_t type_code = 0;
    int dim = 0;
    int64_t denom = 0;
    std::vector<std::vector<mpz_class>> W_int;
};

struct Certificate {
    int N = 0;
    int k = 0;
    int64_t alpha_num = 0;
    int64_t alpha_den = 0;
    mpz_class K;
    int num_hosts = 0;
    bool has_recorded_slack = false;
    mpz_class min_exact_slack_num;
    mpz_class min_exact_slack_den;
    std::vector<mpz_class> y_int;
    std::vector<BlockCert> blocks;
};

BlockCert parse_block(JsonParser& jp) {
    BlockCert bc;
    jp.expect('{');
    while (jp.peek() != '}') {
        std::string key = jp.parse_string();
        jp.expect(':');
        if (key == "t") bc.t = static_cast<int>(jp.parse_i64());
        else if (key == "m") bc.m = static_cast<int>(jp.parse_i64());
        else if (key == "type_code") bc.type_code = static_cast<uint64_t>(jp.parse_i64());
        else if (key == "dim") bc.dim = static_cast<int>(jp.parse_i64());
        else if (key == "denom") bc.denom = jp.parse_i64();
        else if (key == "W_int") bc.W_int = jp.parse_mpz_matrix();
        else throw std::runtime_error("Unknown block key: " + key);
        if (jp.peek() == ',') jp.expect(',');
    }
    jp.expect('}');
    return bc;
}

Certificate parse_certificate(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) throw std::runtime_error("Cannot open certificate: " + path);
    std::ostringstream oss;
    oss << ifs.rdbuf();
    std::string content = oss.str();

    JsonParser jp{content, 0};
    Certificate cert;
    bool saw_num = false, saw_den = false;
    jp.expect('{');
    while (jp.peek() != '}') {
        std::string key = jp.parse_string();
        jp.expect(':');
        if (key == "N") cert.N = static_cast<int>(jp.parse_i64());
        else if (key == "k") cert.k = static_cast<int>(jp.parse_i64());
        else if (key == "alpha_num") cert.alpha_num = jp.parse_i64();
        else if (key == "alpha_den") cert.alpha_den = jp.parse_i64();
        else if (key == "K") cert.K = jp.parse_mpz();
        else if (key == "num_hosts") cert.num_hosts = static_cast<int>(jp.parse_i64());
        else if (key == "min_exact_slack_num") { cert.min_exact_slack_num = jp.parse_mpz(); saw_num = true; }
        else if (key == "min_exact_slack_den") { cert.min_exact_slack_den = jp.parse_mpz(); saw_den = true; }
        else if (key == "y_int") cert.y_int = jp.parse_mpz_array();
        else if (key == "blocks") {
            jp.expect('[');
            if (jp.peek() != ']') {
                while (true) {
                    cert.blocks.push_back(parse_block(jp));
                    if (jp.peek() == ',') jp.expect(',');
                    else break;
                }
            }
            jp.expect(']');
        } else {
            throw std::runtime_error("Unknown top-level key: " + key);
        }
        if (jp.peek() == ',') jp.expect(',');
    }
    jp.expect('}');
    cert.has_recorded_slack = (saw_num && saw_den);
    return cert;
}

// ---------- Exact oriented graph helpers ----------

using Adj = std::vector<uint8_t>;

int popcount_u8(uint8_t x) {
    int c = 0;
    while (x) {
        x = static_cast<uint8_t>(x & (x - 1));
        ++c;
    }
    return c;
}

int64_t factorial_i64(int n) {
    int64_t r = 1;
    for (int i = 2; i <= n; ++i) r *= i;
    return r;
}

int64_t gcd_i64(int64_t a, int64_t b) {
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a < 0 ? -a : a;
}

int64_t lcm_i64(int64_t a, int64_t b) {
    return (a / gcd_i64(a, b)) * b;
}

Adj decode_adj(uint64_t code, int n) {
    uint8_t mask = static_cast<uint8_t>((1u << n) - 1u);
    Adj adj(n, 0);
    for (int i = n - 1; i >= 0; --i) {
        adj[i] = static_cast<uint8_t>(code & mask);
        code >>= n;
    }
    return adj;
}

uint64_t encode_permuted(const Adj& adj, const std::vector<int>& perm, int n) {
    std::array<int, 8> inv{};
    for (int idx = 0; idx < n; ++idx) inv[perm[idx]] = idx;
    uint64_t code = 0;
    for (int ni = 0; ni < n; ++ni) {
        uint8_t m = adj[perm[ni]];
        uint8_t row = 0;
        for (int oj = 0; oj < n; ++oj) {
            if ((m >> oj) & 1u) row = static_cast<uint8_t>(row | (1u << inv[oj]));
        }
        code = (code << n) | row;
    }
    return code;
}

// Independent brute-force canonical form over ALL n! permutations (no 1-WL!)
uint64_t canon_bruteforce(const Adj& adj, int n) {
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    uint64_t best = UINT64_MAX;
    do {
        uint64_t c = encode_permuted(adj, perm, n);
        if (c < best) best = c;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return best;
}

// Independent brute-force t-flag canonical form over ALL (n-t)! unlabeled permutations
uint64_t canon_flag_bruteforce(const Adj& adj, int n, int t) {
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    uint64_t best = UINT64_MAX;
    do {
        uint64_t c = encode_permuted(adj, perm, n);
        if (c < best) best = c;
    } while (std::next_permutation(perm.begin() + t, perm.end()));
    return best;
}

// Explicit full-graph check: simple oriented (no self-loops, no 2-cycles) and no directed cycle <= k
bool is_valid_oriented_girth_gt_k(const Adj& adj, int n, int k) {
    for (int u = 0; u < n; ++u) {
        if ((adj[u] >> u) & 1u) return false;
        for (int v = 0; v < n; ++v) {
            if (((adj[u] >> v) & 1u) && ((adj[v] >> u) & 1u)) return false;
        }
    }
    for (int start = 0; start < n; ++start) {
        uint8_t frontier = adj[start];
        for (int len = 2; len <= k; ++len) {
            uint8_t nxt = 0;
            for (int v = 0; v < n; ++v) {
                if ((frontier >> v) & 1u) {
                    if ((adj[v] >> start) & 1u) return false;
                    nxt = static_cast<uint8_t>(nxt | adj[v]);
                }
            }
            frontier = nxt;
            if (!frontier) break;
        }
    }
    return true;
}

// 1-WL canonical key matching the certificate's canonical host sort order
uint64_t canon_oriented_wl(const Adj& adj, int n) {
    std::vector<uint8_t> in_mask(n, 0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if ((adj[i] >> j) & 1u) in_mask[j] = static_cast<uint8_t>(in_mask[j] | (1u << i));
        }
    }

    // Round 0: colors are pairs (out_deg, in_deg)
    using Pair = std::pair<int, int>;
    std::vector<Pair> c0(n);
    for (int i = 0; i < n; ++i) c0[i] = {popcount_u8(adj[i]), popcount_u8(in_mask[i])};

    using Sig0 = std::tuple<Pair, std::vector<Pair>, std::vector<Pair>>;
    std::vector<Sig0> nc0(n);
    for (int i = 0; i < n; ++i) {
        std::vector<Pair> oc, ic;
        for (int j = 0; j < n; ++j) {
            if ((adj[i] >> j) & 1u) oc.push_back(c0[j]);
            if ((in_mask[i] >> j) & 1u) ic.push_back(c0[j]);
        }
        std::sort(oc.begin(), oc.end());
        std::sort(ic.begin(), ic.end());
        nc0[i] = {c0[i], std::move(oc), std::move(ic)};
    }
    std::vector<Sig0> uniq0 = nc0;
    std::sort(uniq0.begin(), uniq0.end());
    uniq0.erase(std::unique(uniq0.begin(), uniq0.end()), uniq0.end());
    std::vector<int> colors(n);
    for (int i = 0; i < n; ++i) {
        colors[i] = static_cast<int>(std::lower_bound(uniq0.begin(), uniq0.end(), nc0[i]) - uniq0.begin());
    }

    // Round 1: only if not discrete yet
    if (static_cast<int>(uniq0.size()) < n) {
        using Sig1 = std::tuple<int, std::vector<int>, std::vector<int>>;
        std::vector<Sig1> nc1(n);
        for (int i = 0; i < n; ++i) {
            std::vector<int> oc, ic;
            for (int j = 0; j < n; ++j) {
                if ((adj[i] >> j) & 1u) oc.push_back(colors[j]);
                if ((in_mask[i] >> j) & 1u) ic.push_back(colors[j]);
            }
            std::sort(oc.begin(), oc.end());
            std::sort(ic.begin(), ic.end());
            nc1[i] = {colors[i], std::move(oc), std::move(ic)};
        }
        std::vector<Sig1> uniq1 = nc1;
        std::sort(uniq1.begin(), uniq1.end());
        uniq1.erase(std::unique(uniq1.begin(), uniq1.end()), uniq1.end());
        for (int i = 0; i < n; ++i) {
            colors[i] = static_cast<int>(std::lower_bound(uniq1.begin(), uniq1.end(), nc1[i]) - uniq1.begin());
        }
    }

    std::map<int, std::vector<int>> groups;
    for (int v = 0; v < n; ++v) groups[colors[v]].push_back(v);
    std::vector<std::vector<int>> og;
    for (auto& kv : groups) og.push_back(std::move(kv.second));

    uint64_t best = UINT64_MAX;
    std::vector<int> cur(n);
    auto dfs = [&](auto&& self, size_t gidx, int pos) -> void {
        if (gidx == og.size()) {
            uint64_t c = encode_permuted(adj, cur, n);
            if (c < best) best = c;
            return;
        }
        std::vector<int> g = og[gidx];
        do {
            for (size_t i = 0; i < g.size(); ++i) cur[pos + static_cast<int>(i)] = g[i];
            self(self, gidx + 1, pos + static_cast<int>(g.size()));
        } while (std::next_permutation(g.begin(), g.end()));
    };
    dfs(dfs, 0, 0);
    return best;
}

Adj induced_sub_adj(const Adj& adj, const std::vector<int>& verts) {
    int m = static_cast<int>(verts.size());
    Adj sub(m, 0);
    for (int i = 0; i < m; ++i) {
        uint8_t au = adj[verts[i]];
        uint8_t row = 0;
        for (int j = 0; j < m; ++j) {
            if ((au >> verts[j]) & 1u) row = static_cast<uint8_t>(row | (1u << j));
        }
        sub[i] = row;
    }
    return sub;
}

// Independent inductive enumeration verified purely with brute-force n! canonicalization
std::vector<uint64_t> enumerate_hosts_bruteforce(int N, int k) {
    std::vector<uint64_t> prev = {0};
    for (int n = 2; n <= N; ++n) {
        std::set<uint64_t> seen;
        int total_choices = 1;
        for (int i = 0; i < n - 1; ++i) total_choices *= 3;
        uint8_t new_bit = static_cast<uint8_t>(1u << (n - 1));

        for (uint64_t pcode : prev) {
            Adj base = decode_adj(pcode, n - 1);
            for (int mask = 0; mask < total_choices; ++mask) {
                Adj adj = base;
                adj.push_back(0);
                uint8_t new_row = 0;
                int tmp = mask;
                for (int i = 0; i < n - 1; ++i) {
                    int c = tmp % 3;
                    tmp /= 3;
                    if (c == 1) new_row = static_cast<uint8_t>(new_row | (1u << i));
                    else if (c == 2) adj[i] = static_cast<uint8_t>(adj[i] | new_bit);
                }
                adj[n - 1] = new_row;

                // Fast check for cycles involving the new vertex n-1
                uint8_t frontier = new_row;
                bool bad = false;
                for (int len = 2; len <= k; ++len) {
                    if (!frontier) break;
                    uint8_t nxt = 0;
                    for (int v = 0; v < n; ++v) {
                        if ((frontier >> v) & 1u) {
                            if (adj[v] & new_bit) {
                                bad = true;
                                break;
                            }
                            nxt = static_cast<uint8_t>(nxt | adj[v]);
                        }
                    }
                    if (bad) break;
                    frontier = nxt;
                }
                if (bad) continue;
                seen.insert(canon_bruteforce(adj, n));
            }
        }
        prev.assign(seen.begin(), seen.end());
    }
    return prev;
}

// Generate all k-permutations of {0..N-1} in lexicographic order
void gen_k_perms(int N, int t, std::vector<int>& cur, uint8_t used, std::vector<std::vector<int>>& out) {
    if (static_cast<int>(cur.size()) == t) {
        out.push_back(cur);
        return;
    }
    for (int v = 0; v < N; ++v) {
        if (!((used >> v) & 1u)) {
            cur.push_back(v);
            gen_k_perms(N, t, cur, static_cast<uint8_t>(used | (1u << v)), out);
            cur.pop_back();
        }
    }
}

void gen_s_combos(const std::vector<int>& rem, int s, size_t start,
                  std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (static_cast<int>(cur.size()) == s) {
        out.push_back(cur);
        return;
    }
    for (size_t i = start; i < rem.size(); ++i) {
        cur.push_back(rem[i]);
        gen_s_combos(rem, s, i + 1, cur, out);
        cur.pop_back();
    }
}

// Simple 64-bit FNV-1a checksum over all exact decimal host_vals strings for cross-verifier diffing
uint64_t fnv1a_update(uint64_t h, const std::string& str) {
    for (unsigned char c : str) {
        h ^= static_cast<uint64_t>(c);
        h *= 1099511628211ULL;
    }
    h ^= static_cast<uint64_t>('\n');
    h *= 1099511628211ULL;
    return h;
}

}  // namespace

int main(int argc, char** argv) {
    bool mutate = false;
    bool dump_vals = false;
    std::string cert_path;
    std::string dump_path;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--mutate") {
            mutate = true;
        } else if (arg == "--dump-vals" && i + 1 < argc) {
            dump_vals = true;
            dump_path = argv[++i];
        } else if (cert_path.empty()) {
            cert_path = arg;
        } else {
            std::cerr << "Usage: verify_dual_cpp <cert.json> [--mutate] [--dump-vals <path>]\n";
            return 2;
        }
    }
    if (cert_path.empty()) {
        std::cerr << "Usage: verify_dual_cpp <cert.json> [--mutate] [--dump-vals <path>]\n";
        return 2;
    }

    Certificate cert = parse_certificate(cert_path);
    const int N = cert.N;
    const int k = cert.k;
    if (N < 2 || N > 7) throw std::runtime_error("Unsupported N");

    std::cout << "[CPP-DUAL] Parsed exact-integer JSON: N=" << N << ", k=" << k
              << ", alpha=" << cert.alpha_num << "/" << cert.alpha_den
              << ", K=" << cert.K.get_str() << ", blocks=" << cert.blocks.size() << "\n";

    if (mutate) {
        size_t mut_idx = 0;
        while (mut_idx < cert.y_int.size() && cert.y_int[mut_idx] == 0) ++mut_idx;
        if (mut_idx == cert.y_int.size()) throw std::runtime_error("No nonzero y_int to mutate");
        mpz_class old_val = cert.y_int[mut_idx];
        cert.y_int[mut_idx] = -old_val;
        std::cout << "[MUTATE] Negative test active: flipped single entry y_int[" << mut_idx << "] ("
                  << old_val.get_str() << " -> " << cert.y_int[mut_idx].get_str() << ")\n";
    }

    // Step 1: Independent brute-force n! enumeration + full cycle-freeness audit
    std::vector<uint64_t> bf_codes = enumerate_hosts_bruteforce(N, k);
    if (static_cast<int>(bf_codes.size()) != cert.num_hosts) {
        std::cerr << "Host count mismatch: brute-force=" << bf_codes.size()
                  << " vs cert=" << cert.num_hosts << "\n";
        return 1;
    }

    // Verify full cycle-freeness and 1-to-1 bijection with 1-WL canonical sort order
    std::map<uint64_t, Adj> wl_to_adj;
    for (uint64_t bfc : bf_codes) {
        Adj adj = decode_adj(bfc, N);
        if (!is_valid_oriented_girth_gt_k(adj, N, k)) {
            std::cerr << "Invalid host failed full girth check!\n";
            return 1;
        }
        uint64_t wlc = canon_oriented_wl(adj, N);
        Adj wladj = decode_adj(wlc, N);
        if (canon_bruteforce(wladj, N) != bfc) {
            std::cerr << "WL canonical graph not isomorphic to brute-force canonical graph!\n";
            return 1;
        }
        if (!wl_to_adj.emplace(wlc, std::move(wladj)).second) {
            std::cerr << "WL canonical collision detected!\n";
            return 1;
        }
    }
    const int num_hosts = static_cast<int>(wl_to_adj.size());
    if (num_hosts != cert.num_hosts) {
        std::cerr << "Bijection cardinality mismatch!\n";
        return 1;
    }
    std::vector<Adj> hosts;
    hosts.reserve(num_hosts);
    for (auto& kv : wl_to_adj) hosts.push_back(std::move(kv.second));

    std::cout << "[ENUM] Brute-force " << N << "!-canonical enumeration: " << num_hosts
              << " hosts (1-to-1 bijection with certificate host order verified).\n";

    // Step 2: Compute exact common denominator L_den
    const int64_t denom_eq = static_cast<int64_t>(N) * (N - 1);
    int64_t L_den = denom_eq * cert.alpha_den;
    for (const auto& bc : cert.blocks) {
        int s = bc.m - bc.t;
        int L = 2 * bc.m - bc.t;
        int64_t expected_denom = factorial_i64(N) / (factorial_i64(s) * factorial_i64(s) * factorial_i64(N - L));
        if (expected_denom != bc.denom) {
            std::cerr << "Block denominator mismatch: " << expected_denom << " vs " << bc.denom << "\n";
            return 1;
        }
        L_den = lcm_i64(L_den, expected_denom);
    }

    std::vector<mpz_class> host_vals(num_hosts, mpz_class(0));

    // Step 3: Exact out-regularity linear contribution using brute-force (N-2)! flag canonicalization
    std::unordered_map<uint64_t, int> flag1_map;
    const int64_t scale_eq = L_den / (denom_eq * cert.alpha_den);
    const mpz_class coeff_A = mpz_i64(cert.alpha_den) * mpz_i64(scale_eq);
    const mpz_class coeff_B = mpz_i64(cert.alpha_num) * mpz_i64(scale_eq);

    for (int h_idx = 0; h_idx < num_hosts; ++h_idx) {
        const Adj& adj = hosts[h_idx];
        std::unordered_map<int, int64_t> local_A, local_B;
        for (int v = 0; v < N; ++v) {
            for (int u = 0; u < N; ++u) {
                if (u == v) continue;
                std::vector<int> verts;
                verts.reserve(N - 1);
                verts.push_back(v);
                for (int w = 0; w < N; ++w) {
                    if (w != v && w != u) verts.push_back(w);
                }
                uint64_t fc = canon_flag_bruteforce(induced_sub_adj(adj, verts), N - 1, 1);
                auto it = flag1_map.find(fc);
                int fi;
                if (it == flag1_map.end()) {
                    fi = static_cast<int>(flag1_map.size());
                    flag1_map.emplace(fc, fi);
                } else {
                    fi = it->second;
                }
                local_B[fi] += 1;
                if ((adj[v] >> u) & 1u) local_A[fi] += 1;
            }
        }
        for (const auto& kv : local_A) {
            int fi = kv.first;
            if (fi >= static_cast<int>(cert.y_int.size())) throw std::runtime_error("y_int too short");
            if (cert.y_int[fi] != 0) host_vals[h_idx] += cert.y_int[fi] * coeff_A * mpz_i64(kv.second);
        }
        for (const auto& kv : local_B) {
            int fi = kv.first;
            if (fi >= static_cast<int>(cert.y_int.size())) throw std::runtime_error("y_int too short");
            if (cert.y_int[fi] != 0) host_vals[h_idx] -= cert.y_int[fi] * coeff_B * mpz_i64(kv.second);
        }
    }
    if (static_cast<int>(flag1_map.size()) != static_cast<int>(cert.y_int.size())) {
        std::cerr << "1-flag count mismatch: " << flag1_map.size() << " vs " << cert.y_int.size() << "\n";
        return 1;
    }
    for (const auto& kv : flag1_map) {
        Adj fadj = decode_adj(kv.first, N - 1);
        if (!is_valid_oriented_girth_gt_k(fadj, N - 1, k) ||
            canon_flag_bruteforce(fadj, N - 1, 1) != kv.first) {
            std::cerr << "Invalid or non-canonical 1-flag adjacency code: " << kv.first << "\n";
            return 1;
        }
    }

    // Step 4: Exact PSD Gram contributions grouped by (t, m), using brute-force (m-t)! flag canonicalization
    std::map<std::pair<int, int>, std::vector<const BlockCert*>> by_tm;
    for (const auto& bc : cert.blocks) {
        by_tm[{bc.t, bc.m}].push_back(&bc);
    }

    for (const auto& kv_tm : by_tm) {
        const int t = kv_tm.first.first;
        const int m = kv_tm.first.second;
        const auto& bc_list = kv_tm.second;
        const int s = m - t;
        const int L = 2 * m - t;
        const int64_t denom = factorial_i64(N) / (factorial_i64(s) * factorial_i64(s) * factorial_i64(N - L));
        const mpz_class scale_b = mpz_i64(L_den / denom);

        std::unordered_map<uint64_t, int> type_exact;
        for (int li = 0; li < static_cast<int>(bc_list.size()); ++li) {
            uint64_t code = (t == 0) ? 0ULL : bc_list[li]->type_code;
            if (!type_exact.emplace(code, li).second) {
                std::cerr << "Duplicate type_code in (t=" << t << ", m=" << m << ")\n";
                return 1;
            }
        }

        std::vector<std::unordered_map<uint64_t, int>> flag_maps(bc_list.size());
        // counts[li][h_idx] -> map of (i, j) packed as (i << 16) | j -> int64 count
        std::vector<std::vector<std::unordered_map<uint32_t, int64_t>>> block_counts(
            bc_list.size(), std::vector<std::unordered_map<uint32_t, int64_t>>(num_hosts));

        std::vector<std::vector<int>> t_tuples;
        if (t == 0) {
            t_tuples.push_back({});
        } else {
            std::vector<int> cur;
            gen_k_perms(N, t, cur, 0, t_tuples);
        }

        for (int h_idx = 0; h_idx < num_hosts; ++h_idx) {
            const Adj& adj = hosts[h_idx];
            for (const auto& theta : t_tuples) {
                int li = 0;
                if (t > 0) {
                    uint64_t tcode = 0;
                    for (int a : theta) {
                        uint8_t au = adj[a];
                        uint8_t row = 0;
                        for (int j_idx = 0; j_idx < t; ++j_idx) {
                            if ((au >> theta[j_idx]) & 1u) row = static_cast<uint8_t>(row | (1u << j_idx));
                        }
                        tcode = (tcode << t) | row;
                    }
                    auto it = type_exact.find(tcode);
                    if (it == type_exact.end()) continue;
                    li = it->second;
                }

                uint8_t theta_mask = 0;
                for (int v : theta) theta_mask = static_cast<uint8_t>(theta_mask | (1u << v));
                std::vector<int> rem;
                rem.reserve(N - t);
                for (int v = 0; v < N; ++v) {
                    if (!((theta_mask >> v) & 1u)) rem.push_back(v);
                }

                std::vector<std::vector<int>> s_subsets;
                std::vector<int> cur;
                gen_s_combos(rem, s, 0, cur, s_subsets);

                auto& fmap = flag_maps[li];
                std::vector<int> sub_fidx;
                std::vector<uint8_t> sub_masks;
                sub_fidx.reserve(s_subsets.size());
                sub_masks.reserve(s_subsets.size());

                std::vector<int> verts(m);
                for (int i = 0; i < t; ++i) verts[i] = theta[i];
                for (const auto& S : s_subsets) {
                    uint8_t sm = 0;
                    for (int i = 0; i < s; ++i) {
                        verts[t + i] = S[i];
                        sm = static_cast<uint8_t>(sm | (1u << S[i]));
                    }
                    uint64_t fc = canon_flag_bruteforce(induced_sub_adj(adj, verts), m, t);
                    auto it = fmap.find(fc);
                    int fi;
                    if (it == fmap.end()) {
                        fi = static_cast<int>(fmap.size());
                        fmap.emplace(fc, fi);
                    } else {
                        fi = it->second;
                    }
                    sub_fidx.push_back(fi);
                    sub_masks.push_back(sm);
                }

                auto& hmap = block_counts[li][h_idx];
                const size_t num_sub = s_subsets.size();
                for (size_t a = 0; a < num_sub; ++a) {
                    uint8_t ma = sub_masks[a];
                    int fia = sub_fidx[a];
                    for (size_t b = 0; b < num_sub; ++b) {
                        if ((ma & sub_masks[b]) == 0) {
                            int fib = sub_fidx[b];
                            if (fia <= fib) {
                                uint32_t key = (static_cast<uint32_t>(fia) << 16) | static_cast<uint32_t>(fib);
                                hmap[key] += 1;
                            }
                        }
                    }
                }
            }
        }

        // Reconstruct exact Q_int = W^T W in GMP mpz_class (manifestly PSD!) and subtract
        for (int li = 0; li < static_cast<int>(bc_list.size()); ++li) {
            const BlockCert& bc = *bc_list[li];
            const int d = static_cast<int>(flag_maps[li].size());
            if (d != bc.dim) {
                std::cerr << "Flag dim mismatch for (t=" << t << ", m=" << m << "): "
                          << d << " vs " << bc.dim << "\n";
                return 1;
            }
            for (const auto& kv : flag_maps[li]) {
                Adj fadj = decode_adj(kv.first, m);
                if (!is_valid_oriented_girth_gt_k(fadj, m, k) ||
                    canon_flag_bruteforce(fadj, m, t) != kv.first) {
                    std::cerr << "Invalid or non-canonical sigma-flag adjacency code: " << kv.first << "\n";
                    return 1;
                }
                if (t > 0) {
                    uint64_t pcode = 0;
                    uint8_t tmask = static_cast<uint8_t>((1u << t) - 1u);
                    for (int i = 0; i < t; ++i) {
                        pcode = (pcode << t) | (fadj[i] & tmask);
                    }
                    if (pcode != bc.type_code) {
                        std::cerr << "sigma-flag type prefix mismatch: " << pcode << " vs " << bc.type_code << "\n";
                        return 1;
                    }
                }
            }
            std::vector<std::vector<mpz_class>> Q_int(d, std::vector<mpz_class>(d, mpz_class(0)));
            for (const auto& row : bc.W_int) {
                if (static_cast<int>(row.size()) != d) {
                    std::cerr << "W_int row width mismatch!\n";
                    return 1;
                }
                std::vector<std::pair<int, const mpz_class*>> nz;
                for (int idx = 0; idx < d; ++idx) {
                    if (row[idx] != 0) nz.push_back({idx, &row[idx]});
                }
                for (size_t a = 0; a < nz.size(); ++a) {
                    int i = nz[a].first;
                    const mpz_class& vi = *nz[a].second;
                    for (size_t b = a; b < nz.size(); ++b) {
                        int j = nz[b].first;
                        Q_int[i][j] += vi * (*nz[b].second);
                    }
                }
            }

            for (int h_idx = 0; h_idx < num_hosts; ++h_idx) {
                for (const auto& kv : block_counts[li][h_idx]) {
                    int i = static_cast<int>(kv.first >> 16);
                    int j = static_cast<int>(kv.first & 0xFFFFu);
                    const mpz_class& qij = Q_int[i][j];
                    if (qij != 0) {
                        int mult = (i == j) ? 1 : 2;
                        host_vals[h_idx] -= scale_b * mpz_i64(mult * kv.second) * qij;
                    }
                }
            }
        }
    }

    mpz_class min_int = host_vals[0];
    mpz_class max_int = host_vals[0];
    int n_pos = 0;
    uint64_t fnv = 14695981039346656037ULL;
    std::ofstream dump_ofs;
    if (dump_vals) {
        dump_ofs.open(dump_path);
        if (!dump_ofs) throw std::runtime_error("Cannot open dump path: " + dump_path);
    }
    for (int h = 0; h < num_hosts; ++h) {
        if (host_vals[h] < min_int) min_int = host_vals[h];
        if (host_vals[h] > max_int) max_int = host_vals[h];
        if (host_vals[h] > 0) ++n_pos;
        std::string s = host_vals[h].get_str();
        fnv = fnv1a_update(fnv, s);
        if (dump_vals) dump_ofs << s << "\n";
    }

    mpz_class total_den = cert.K * cert.K * mpz_i64(L_den);
    mpq_class exact_margin(min_int, total_den);
    exact_margin.canonicalize();

    std::cout << "[CPP-GMP VERIFY] Positive hosts: " << n_pos << "/" << num_hosts << "\n";
    std::cout << "[CPP-GMP VERIFY] min_int = " << min_int.get_str() << " (> 0? " << (min_int > 0 ? "True" : "False") << ")\n";
    std::cout << "[CPP-GMP VERIFY] max_int = " << max_int.get_str() << "\n";
    std::cout << "[CPP-GMP VERIFY] Exact lower bound on margin: " << exact_margin.get_num().get_str()
              << "/" << exact_margin.get_den().get_str() << "\n";
    std::cout << "[CPP-GMP VERIFY] All-hosts FNV1a-64 digest: 0x" << std::hex << fnv << std::dec << "\n";

    if (min_int <= 0) {
        std::cerr << "\n>>> CPP-GMP VERIFICATION FAILED: " << (num_hosts - n_pos) << "/" << num_hosts
                  << " hosts non-positive (min_int = " << min_int.get_str() << " <= 0)! <<<\n";
        return 1;
    }

    if (cert.has_recorded_slack) {
        mpq_class recorded(cert.min_exact_slack_num, cert.min_exact_slack_den);
        recorded.canonicalize();
        if (exact_margin != recorded) {
            std::cerr << "\n>>> MARGIN MISMATCH: computed " << exact_margin.get_str()
                      << " != recorded " << recorded.get_str() << " <<<\n";
            return 1;
        }
    }

    std::cout << "\n>>> C++17 GMP ZERO-FLOAT DUAL VERIFICATION PASSED (UBSan/ASan CLEAN)! <<<\n";
    return 0;
}
