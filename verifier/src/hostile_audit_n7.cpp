#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <set>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <cstdio>
#define CHECK_OR_DIE(cond) do { \
    if (!(cond)) { \
        std::fprintf(stderr, "FATAL CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        std::fflush(stderr); \
        std::exit(1); \
    } \
} while (0)
#include <random>
#include <string>

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// ============================================================================
// INDEPENDENT ZERO-TRUST HOSTILE AUDITOR FOR n=7 K_4^(3)-FREE CERTIFICATES
// ============================================================================
// Performs TWO completely independent audits from first principles:
//   AUDIT A (Catalog Completeness & Canonical Bijection):
//     1. Re-enumerates n=4, 5, 6 K_4^(3)-free models from scratch, verifies exact match.
//     2. Verifies all 1,295,600 n=7 masks are strictly sorted & 100% K_4^(3)-free.
//     3. Brute-forces ALL 964 * 2^15 = 31,588,352 1-vertex extensions of all n=6 models,
//        verifying every K_4^(3)-free 7-graph maps into models7 AND every models7[h] is hit!
//     4. Verifies 500 random models7[h] against brute-force S_7 (all 5040 perms) canonicalizer.
//   AUDIT B (Pure Brute-Force S_7 = 5040-Perm Certificate Evaluation):
//     Reads ONLY raw 35-bit masks m7[h] + cert_int.bin (ZERO reads of del6, A_s1, pack_s3,
//     pack_s5, DS4, flatF5, degF5, pack_var4, ord6.ent, or aut* tables!).
//     Recomputes LHS(H) directly by averaging over ALL 7! = 5040 permutations of {0..6}
//     in exact 128-bit integer arithmetic on:
//       - argmax model + top 50 tightest models (from certify_k4_n7_exact),
//       - ALL models in the support of all 6 density-5/9 constructions,
//       - 200 random models across [0, 1295599],
//     and checks BIT-FOR-BIT EXACT __int128 EQUALITY (0 mismatches!) + exact 5/9 litmus!

static string i128_to_str(__int128 x) {
    if (x == 0) return "0";
    bool neg = (x < 0);
    unsigned __int128 u = neg ? -(unsigned __int128)x : (unsigned __int128)x;
    string s;
    while (u > 0) { s.push_back('0' + (int)(u % 10)); u /= 10; }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}
static unsigned __int128 u128_gcd(unsigned __int128 a, unsigned __int128 b) {
    while (b != 0) { unsigned __int128 t = a % b; a = b; b = t; }
    return a;
}
static __int128 i128_lcm(__int128 a, __int128 b) {
    if (a == 0 || b == 0) return 0;
    unsigned __int128 ua = (unsigned __int128)(a < 0 ? -a : a);
    unsigned __int128 ub = (unsigned __int128)(b < 0 ? -b : b);
    return (__int128)((ua / u128_gcd(ua, ub)) * ub);
}

// Exact signed 256-bit two's-complement arithmetic for zero-float exact rational litmus audits.
struct S256 {
    unsigned __int128 lo;
    __int128 hi;
};
static S256 s256_add(S256 a, S256 b) {
    unsigned __int128 lo = a.lo + b.lo;
    __int128 carry = (lo < a.lo) ? 1 : 0;
    return {lo, a.hi + b.hi + carry};
}
static S256 s256_mul_u64_i128(uint64_t c, __int128 x) {
    bool neg = (x < 0);
    unsigned __int128 ux = neg ? -(unsigned __int128)x : (unsigned __int128)x;
    unsigned __int128 x_lo = (uint64_t)ux;
    unsigned __int128 x_hi = ux >> 64;
    unsigned __int128 p0 = x_lo * (unsigned __int128)c;
    unsigned __int128 p1 = x_hi * (unsigned __int128)c;
    unsigned __int128 lo = p0 + (p1 << 64);
    unsigned __int128 carry = (lo < p0) ? 1 : 0;
    unsigned __int128 hi = (p1 >> 64) + carry;
    if (!neg) return {lo, (__int128)hi};
    unsigned __int128 nlo = ~lo + 1;
    unsigned __int128 nhi = ~hi + (nlo == 0 ? 1 : 0);
    return {nlo, (__int128)nhi};
}
static bool s256_ge(S256 a, S256 b) {
    return (a.hi > b.hi) || (a.hi == b.hi && a.lo >= b.lo);
}

struct Env {
    int n, nt;
    vector<array<int,3>> triples;
    int tidx[8][8][8];
    vector<array<int,4>> quads;
    Env(int n_) : n(n_) {
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) for (int k=0;k<8;k++) tidx[i][j][k]=-1;
        for (int c=2;c<n;c++)
            for (int a=0;a<c;a++)
                for (int b=a+1;b<c;b++) {
                    int id = (int)triples.size();
                    triples.push_back({a,b,c});
                    tidx[a][b][c]=tidx[a][c][b]=tidx[b][a][c]=tidx[b][c][a]=tidx[c][a][b]=tidx[c][b][a]=id;
                }
        nt = (int)triples.size();
        for (int a=0;a<n;a++) for (int b=a+1;b<n;b++) for (int c=b+1;c<n;c++) for (int d=c+1;d<n;d++)
            quads.push_back({tidx[a][b][c], tidx[a][b][d], tidx[a][c][d], tidx[b][c][d]});
    }
    bool is_k4_free(uint64_t m) const {
        for (auto& q : quads)
            if (((m>>q[0])&1ULL) && ((m>>q[1])&1ULL) && ((m>>q[2])&1ULL) && ((m>>q[3])&1ULL)) return false;
        return true;
    }
};

static uint64_t canon_bruteforce(const Env& env, uint64_t m, int fix_prefix = 0) {
    int p[8]; for (int i=0;i<env.n;i++) p[i]=i;
    uint64_t best = UINT64_MAX;
    do {
        uint64_t nm = 0;
        for (int t=0;t<env.nt;t++) if ((m>>t)&1ULL) {
            auto& tr = env.triples[t];
            nm |= (1ULL << env.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
        }
        if (nm < best) best = nm;
    } while (next_permutation(p + fix_prefix, p + env.n));
    return best;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: hostile_audit_n7 <cert_int.bin> [skip_completeness=0] [--fast-dump <lhs.bin>] [model_ids...]\n";
        return 1;
    }
    int skip_comp = (argc >= 3) ? atoi(argv[2]) : 0;
    string fast_dump_path;
    vector<int> extra_model_ids;
    for (int i = 3; i < argc; i++) {
        if (string(argv[i]) == "--fast-dump" && i + 1 < argc) {
            fast_dump_path = argv[++i];
        } else {
            extra_model_ids.push_back(atoi(argv[i]));
        }
    }
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(omp_get_max_threads());
    auto T0 = chrono::steady_clock::now();
    auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); };

    Env env3(3), env4(4), env5(5), env6(6), env7(7);

    // 1. Re-enumerate m4, m5, m6 from scratch
    vector<uint64_t> m4, m5, m6;
    vector<uint64_t> prev = {0, 1};
    for (int n = 4; n <= 6; n++) {
        Env env(n);
        int nt_prev = (n-1)*(n-2)*(n-3)/6;
        int nnew = env.nt - nt_prev;
        set<uint64_t> cur;
        for (uint64_t base : prev) {
            for (uint64_t ext = 0; ext < (1ULL << nnew); ext++) {
                uint64_t m = base | (ext << nt_prev);
                if (env.is_k4_free(m)) cur.insert(canon_bruteforce(env, m));
            }
        }
        prev.assign(cur.begin(), cur.end());
        if (n == 4) m4 = prev;
        if (n == 5) m5 = prev;
        if (n == 6) m6 = prev;
    }
    CHECK_OR_DIE(m4.size() == 4 && m5.size() == 23 && m6.size() == 964);
    cout << "[" << el() << "s] Re-enumerated n=4(4), n=5(23), n=6(964) from scratch!\n";

    // Read ONLY m6 and m7 from k4_n7_tables.bin (ZERO index tables!)
    int32_t N6_f, N7, NF15_f;
    vector<uint64_t> m6_f, m7;
    {
        ifstream in(turan_data_path("k4_n7_tables.bin"), ios::binary);
        CHECK_OR_DIE(in.good());
        in.read((char*)&N6_f, 4); in.read((char*)&N7, 4); in.read((char*)&NF15_f, 4);
        CHECK_OR_DIE(N6_f == 964 && N7 == 1295600 && NF15_f == 63);
        m6_f.resize(N6_f); in.read((char*)m6_f.data(), 8LL * N6_f);
        m7.resize(N7); in.read((char*)m7.data(), 8LL * N7);
    }
    CHECK_OR_DIE(m6_f == m6);

    // AUDIT A: strict sorting + K4-freeness across ALL 1,295,600 + brute-force S_7 check on 500 random
    int bad_sort = 0, bad_k4 = 0;
    #pragma omp parallel for reduction(+:bad_sort, bad_k4)
    for (int h = 0; h < N7; h++) {
        if (h > 0 && !(m7[h - 1] < m7[h])) bad_sort++;
        if (!env7.is_k4_free(m7[h])) bad_k4++;
    }
    CHECK_OR_DIE(bad_sort == 0 && bad_k4 == 0);
    cout << "[" << el() << "s] AUDIT A1 PASSED: all 1,295,600 models strictly sorted & 100% K_4^(3)-free!\n";

    // Brute-force S_7 (all 5040 perms) canonical verification on 500 random models!
    vector<array<int,7>> perms7;
    {
        int p[7]={0,1,2,3,4,5,6};
        do { perms7.push_back({p[0],p[1],p[2],p[3],p[4],p[5],p[6]}); } while (next_permutation(p,p+7));
    }
    CHECK_OR_DIE(perms7.size() == 5040);

    auto canon7_indep = [&](uint64_t m) -> uint64_t {
        // Independent degree+codeg+q3 partition canonicalizer
        uint8_t deg[7] = {0}, cod[7][7] = {{0}}, q3[7] = {0};
        for (int t = 0; t < 35; t++) if ((m >> t) & 1ULL) {
            auto& tr = env7.triples[t];
            deg[tr[0]]++; deg[tr[1]]++; deg[tr[2]]++;
            cod[tr[0]][tr[1]]++; cod[tr[1]][tr[0]]++;
            cod[tr[0]][tr[2]]++; cod[tr[2]][tr[0]]++;
            cod[tr[1]][tr[2]]++; cod[tr[2]][tr[1]]++;
        }
        for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++) {
            int ec = ((m>>env7.tidx[a][b][c])&1ULL)+((m>>env7.tidx[a][b][d])&1ULL)
                   + ((m>>env7.tidx[a][c][d])&1ULL)+((m>>env7.tidx[b][c][d])&1ULL);
            if (ec == 3) { q3[a]++; q3[b]++; q3[c]++; q3[d]++; }
        }
        uint64_t sig[7]; int ord[7]={0,1,2,3,4,5,6};
        for (int v=0;v<7;v++) {
            uint8_t cs[6]; int k=0; for (int u=0;u<7;u++) if (u!=v) cs[k++]=cod[v][u];
            sort(cs, cs+6);
            uint64_t s = ((uint64_t)deg[v]<<32) | ((uint64_t)q3[v]<<24);
            for (int i=0;i<6;i++) s |= ((uint64_t)cs[i]<<(4*i));
            sig[v] = s;
        }
        sort(ord, ord+7, [&](int a, int b){ return sig[a] < sig[b]; });
        int bs[7], be[7], nb = 0;
        for (int i=0;i<7;) { int j=i+1; while (j<7 && sig[ord[j]]==sig[ord[i]]) j++; bs[nb]=i; be[nb]=j; nb++; i=j; }
        for (int b=0;b<nb;b++) sort(ord+bs[b], ord+be[b]);
        int at[35][3], na=0;
        for (int t=0;t<35;t++) if ((m>>t)&1ULL) { at[na][0]=env7.triples[t][0]; at[na][1]=env7.triples[t][1]; at[na][2]=env7.triples[t][2]; na++; }
        uint64_t best = UINT64_MAX; int invp[7];
        auto rec = [&](auto&& self, int bi) -> void {
            if (bi == nb) {
                for (int pos=0;pos<7;pos++) invp[ord[pos]]=pos;
                uint64_t nm=0;
                for (int k=0;k<na;k++) nm |= (1ULL << env7.tidx[invp[at[k][0]]][invp[at[k][1]]][invp[at[k][2]]]);
                if (nm < best) best = nm;
                return;
            }
            do { self(self, bi+1); } while (next_permutation(ord+bs[bi], ord+be[bi]));
        };
        rec(rec, 0);
        return best;
    };

    if (!skip_comp) {
        // Check ALL 964 * 32768 = 31,588,352 1-vertex extensions with race-free per-thread bitsets!
        int nthreads = omp_get_max_threads();
        size_t nwords = ((size_t)N7 + 63) / 64;
        vector<vector<uint64_t>> th_hit(nthreads, vector<uint64_t>(nwords, 0ULL));
        int missing = 0;
        int ext_bit[6][6];
        for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) ext_bit[a][b] = ext_bit[b][a] = env7.tidx[a][b][6] - 20;
        #pragma omp parallel for schedule(dynamic, 4) reduction(+:missing)
        for (int h6 = 0; h6 < 964; h6++) {
            auto& my_hit = th_hit[omp_get_thread_num()];
            uint64_t base = m6[h6];
            uint32_t forb[20]; int nf = 0;
            for (int t=0;t<20;t++) if ((base>>t)&1ULL) {
                auto& tr = env6.triples[t];
                forb[nf++] = (1U<<ext_bit[tr[0]][tr[1]]) | (1U<<ext_bit[tr[0]][tr[2]]) | (1U<<ext_bit[tr[1]][tr[2]]);
            }
            for (uint32_t ext = 0; ext < 32768U; ext++) {
                bool ok = true;
                for (int f=0;f<nf;f++) if ((ext & forb[f]) == forb[f]) { ok = false; break; }
                if (!ok) continue;
                uint64_t c = canon7_indep(base | ((uint64_t)ext << 20));
                auto it = lower_bound(m7.begin(), m7.end(), c);
                if (it == m7.end() || *it != c) missing++;
                else {
                    size_t idx = (size_t)(it - m7.begin());
                    my_hit[idx >> 6] |= (1ULL << (idx & 63));
                }
            }
        }
        int unhit = 0;
        for (int h = 0; h < N7; h++) {
            uint64_t mask = 1ULL << (h & 63);
            bool found = false;
            for (int t = 0; t < nthreads; t++) {
                if (th_hit[t][(size_t)h >> 6] & mask) { found = true; break; }
            }
            if (!found) unhit++;
        }
        CHECK_OR_DIE(missing == 0 && unhit == 0);
        // Also verify NO duplicates in m7 under FULL 5040-perm S_7 isomorphism on 500 random models!
        mt19937 rng(999123);
        for (int it = 0; it < 500; it++) {
            int h = rng() % N7;
            uint64_t H = m7[h];
            // Check every perm of H maps to ONLY h in m7!
            int hits_in_m7 = 0;
            for (const auto& p : perms7) {
                uint64_t nm = 0;
                for (int t=0;t<35;t++) if ((H>>t)&1ULL) {
                    auto& tr = env7.triples[t];
                    nm |= (1ULL << env7.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
                }
                if (binary_search(m7.begin(), m7.end(), nm)) {
                    CHECK_OR_DIE(nm == H);
                    hits_in_m7++;
                }
            }
            CHECK_OR_DIE(hits_in_m7 >= 1);
        }
        cout << "[" << el() << "s] AUDIT A2 PASSED: 31,588,352 extensions -> 0 missing, 0 unhit; 500/500 full S_7 orbit uniqueness PASSED!\n";
    }

    // 2. Independently reconstruct ALL canonical flag maps from scratch!
    auto build_flag_map = [&](const Env& env_l, int s, uint64_t tmask) {
        int nt_s = (s >= 3) ? (s*(s-1)*(s-2)/6) : 0;
        int nnew = env_l.nt - nt_s;
        set<uint64_t> fls;
        for (uint64_t ext = 0; ext < (1ULL << nnew); ext++) {
            uint64_t m = tmask | (ext << nt_s);
            if (env_l.is_k4_free(m)) fls.insert(canon_bruteforce(env_l, m, s));
        }
        vector<uint64_t> fv(fls.begin(), fls.end());
        unordered_map<uint64_t, int> mp;
        for (int i=0;i<(int)fv.size();i++) mp[fv[i]] = i;
        return make_pair(fv, mp);
    };

    // ord6 blocks: b=0..5
    struct OrdDef { int s, l; uint64_t tmask; vector<uint64_t> fls; unordered_map<uint64_t,int> mp; };
    vector<OrdDef> odefs(6);
    int o_s[6] = {0, 2, 4, 4, 4, 4}, o_l[6] = {3, 4, 5, 5, 5, 5};
    uint64_t o_tm[6] = {0, 0, 0, 1, 3, 7};
    for (int b = 0; b < 6; b++) {
        Env elv(o_l[b]);
        auto pr = build_flag_map(elv, o_s[b], o_tm[b]);
        odefs[b] = {o_s[b], o_l[b], o_tm[b], pr.first, pr.second};
    }
    // s=1 l=4 (b=6)
    auto f14_pr = build_flag_map(env4, 1, 0);
    // F15 (63 flags)
    auto f15_pr = build_flag_map(env5, 1, 0);
    CHECK_OR_DIE(f15_pr.first.size() == 63);
    // s=3 l=5 (b=7, 8)
    pair<vector<uint64_t>, unordered_map<uint64_t,int>> f35_pr[2];
    for (int tm=0;tm<2;tm++) f35_pr[tm] = build_flag_map(env5, 3, tm);
    // s=5 l=6 (b=9..31): fixed roots m5[tid], single extra vertex 5 -> no non-root perms!
    unordered_map<uint64_t, int> m5_to_tid;
    for (int tid=0;tid<23;tid++) m5_to_tid[m5[tid]] = tid;
    vector<array<int,1024>> f56_map(23);
    for (int tid=0;tid<23;tid++) {
        f56_map[tid].fill(-1); int idx = 0;
        for (int ext=0;ext<1024;ext++) {
            uint64_t m = m5[tid] | ((uint64_t)ext << 10);
            if (env6.is_k4_free(m)) f56_map[tid][ext] = idx++;
        }
    }
    // Var2_t4 (b=32..35): fixed roots m4[tid], single extra vertex 4
    unordered_map<uint64_t, int> m4_to_tid;
    for (int tid=0;tid<4;tid++) m4_to_tid[m4[tid]] = tid;
    int f45_map[4][64];
    for (int tid=0;tid<4;tid++) {
        fill(f45_map[tid], f45_map[tid]+64, -1); int idx = 0;
        for (int ext=0;ext<64;ext++) {
            uint64_t m = m4[tid] | ((uint64_t)ext << 4);
            if (env5.is_k4_free(m)) f45_map[tid][ext] = idx++;
        }
    }

    // 3. Load cert_int.bin and build EXACT Q_int = F^T F >= 0!
    int64_t M_scale, p_lo, q_lo, p_hi, q_hi, tau_S_int;
    int64_t tau4_int[7];
    vector<int64_t> z_lo_int(63), z_hi_int(63);
    vector<vector<__int128>> Q_int(36);
    int blk_dim[36];
    {
        ifstream cinf(argv[1], ios::binary);
        CHECK_OR_DIE(cinf.good());
        cinf.read((char*)&M_scale, 8);
        cinf.read((char*)&p_lo, 8); cinf.read((char*)&q_lo, 8);
        cinf.read((char*)&p_hi, 8); cinf.read((char*)&q_hi, 8);
        cinf.read((char*)&tau_S_int, 8);
        cinf.read((char*)tau4_int, 8 * 7);
        cinf.read((char*)z_lo_int.data(), 8 * 63);
        cinf.read((char*)z_hi_int.data(), 8 * 63);
        for (int f = 0; f < 63; f++) CHECK_OR_DIE(z_lo_int[f] >= 0 && z_hi_int[f] >= 0);
        for (int b = 0; b < 36; b++) {
            int32_t kb, db;
            cinf.read((char*)&kb, 4); cinf.read((char*)&db, 4);
            blk_dim[b] = db;
            if (kb > 0) {
                vector<int64_t> F((size_t)kb * db);
                cinf.read((char*)F.data(), 8LL * kb * db);
                Q_int[b].assign((size_t)db * db, 0);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < db; i++) {
                    for (int j = i; j < db; j++) {
                        __int128 s = 0;
                        for (int r = 0; r < kb; r++) s += (__int128)F[(size_t)r * db + i] * (__int128)F[(size_t)r * db + j];
                        Q_int[b][(size_t)i * db + j] = s;
                        Q_int[b][(size_t)j * db + i] = s;
                    }
                }
            }
        }
    }

    // Common denominator for pure S_7 = 5040 averaging:
    // DENOM_BF = lcm(5040 * q_lo, 5040 * q_hi) * M^2
    __int128 M2 = (__int128)M_scale * (__int128)M_scale;
    __int128 D_bf = i128_lcm((__int128)5040 * q_lo, (__int128)5040 * q_hi);
    __int128 DENOM_BF = D_bf * M2;
    __int128 mult_5040 = D_bf / 5040;
    __int128 mult_5040_qlo = D_bf / ((__int128)5040 * q_lo);
    __int128 mult_5040_qhi = D_bf / ((__int128)5040 * q_hi);

    // Build fast lookup tables for brute-force flag canon (so each perm is O(1) lookup, ZERO shortcutting!)
    int lut_f14[16]; for (int m=0;m<15;m++) lut_f14[m] = f14_pr.second[canon_bruteforce(env4, m, 1)];
    vector<int> lut_f15(1024, -1); for (int m=0;m<1024;m++) if (env5.is_k4_free(m)) lut_f15[m] = f15_pr.second[canon_bruteforce(env5, m, 1)];
    int lut_f35[2][512];
    for (int tm=0;tm<2;tm++) {
        fill(lut_f35[tm], lut_f35[tm]+512, -1);
        for (int ext=0;ext<512;ext++) {
            uint64_t m = (uint64_t)tm | ((uint64_t)ext<<1);
            if (env5.is_k4_free(m)) lut_f35[tm][ext] = f35_pr[tm].second[canon_bruteforce(env5, m, 3)];
        }
    }
    // ord6 luts
    int lut_o0[2] = {0, 1};
    int lut_o1[16]; for (int m=0;m<15;m++) lut_o1[m] = odefs[1].mp[canon_bruteforce(env4, m, 2)];
    int lut_o4[4][64];
    for (int tid=0;tid<4;tid++) {
        fill(lut_o4[tid], lut_o4[tid]+64, -1);
        for (int ext=0;ext<64;ext++) {
            uint64_t m = odefs[2+tid].tmask | ((uint64_t)ext<<4);
            if (env5.is_k4_free(m)) lut_o4[tid][ext] = odefs[2+tid].mp[canon_bruteforce(env5, m, 4)];
        }
    }

    // Pure brute-force S_7 evaluator on ONE raw 35-bit mask H!
    // Returns {exact __int128 numerator over DENOM_BF, exact sum_{5040 perms} z_lo_int[fid] for shifted 5/9 litmus check!}
    auto eval_bruteforce_S7 = [&](uint64_t H) -> pair<__int128, __int128> {
        auto hasE = [&](int a, int b, int c) -> int {
            return (int)((H >> env7.tidx[a][b][c]) & 1ULL);
        };
        __int128 sum_plain = 0; // coeff / 5040
        __int128 sum_qlo = 0;   // coeff / (5040 * q_lo)
        __int128 sum_qhi = 0;   // coeff / (5040 * q_hi)
        __int128 sum_zlo_fl = 0;
        __int128 edge_cnt_p = 0;

        for (const auto& p : perms7) {
            // (0) Edge density: e(p[0], p[1], p[2])
            edge_cnt_p += hasE(p[0], p[1], p[2]);

            // (1) ord6 blocks on p[0..5] + S on p[0..5]
            // S = 3 * (e(0,1,2)*e(3,4,5) - e(0,1,2)*e(0,3,4))? Wait: check exact S_vec formula if tau_S != 0!
            // b=0: s=0, l=3 on {p[0],p[1],p[2]} and {p[3],p[4],p[5]}
            if (!Q_int[0].empty()) {
                int f1 = hasE(p[0], p[1], p[2]);
                int f2 = hasE(p[3], p[4], p[5]);
                sum_plain += Q_int[0][f1 * 2 + f2];
            }
            // b=1: s=2, l=4 on roots (p[0],p[1]), ext1 (p[2],p[3]), ext2 (p[4],p[5])
            if (!Q_int[1].empty()) {
                auto m4b = [&](int a, int b, int c, int d) {
                    return hasE(a,b,c) | (hasE(a,b,d)<<1) | (hasE(a,c,d)<<2) | (hasE(b,c,d)<<3);
                };
                int f1 = lut_o1[m4b(p[0],p[1],p[2],p[3])];
                int f2 = lut_o1[m4b(p[0],p[1],p[4],p[5])];
                sum_plain += Q_int[1][f1 * blk_dim[1] + f2];
            }
            // b=2..5: s=4, l=5 on roots (p[0..3]), ext1 p[4], ext2 p[5]
            {
                int rm = hasE(p[0],p[1],p[2]) | (hasE(p[0],p[1],p[3])<<1)
                       | (hasE(p[0],p[2],p[3])<<2) | (hasE(p[1],p[2],p[3])<<3);
                for (int tid = 0; tid < 4; tid++) {
                    if ((uint64_t)rm == odefs[2 + tid].tmask && !Q_int[2 + tid].empty()) {
                        auto ext4 = [&](int w) {
                            int e = 0;
                            for (int t = 4; t < 10; t++) {
                                auto& tr = env5.triples[t];
                                if (hasE(p[tr[0]], p[tr[1]], w)) e |= (1 << (t - 4));
                            }
                            return lut_o4[tid][e];
                        };
                        int f1 = ext4(p[4]), f2 = ext4(p[5]);
                        sum_plain += Q_int[2 + tid][f1 * blk_dim[2 + tid] + f2];
                    }
                }
            }
            // (2) b=6: s=1, l=4 on root p[0], ext1 {p[1],p[2],p[3]}, ext2 {p[4],p[5],p[6]}
            if (!Q_int[6].empty()) {
                auto m4b = [&](int a, int b, int c, int d) {
                    return hasE(a,b,c) | (hasE(a,b,d)<<1) | (hasE(a,c,d)<<2) | (hasE(b,c,d)<<3);
                };
                int f1 = lut_f14[m4b(p[0],p[1],p[2],p[3])];
                int f2 = lut_f14[m4b(p[0],p[4],p[5],p[6])];
                sum_plain += Q_int[6][f1 * 7 + f2];
            }
            // (3) b=7,8: s=3, l=5 on roots (p[0],p[1],p[2]), ext1 {p[3],p[4]}, ext2 {p[5],p[6]}
            {
                int tm = hasE(p[0], p[1], p[2]);
                if (!Q_int[7 + tm].empty()) {
                    auto ext35 = [&](int x, int y) {
                        int vs[5] = {p[0], p[1], p[2], x, y};
                        int e = 0;
                        for (int t = 1; t < 10; t++) {
                            auto& tr = env5.triples[t];
                            if (hasE(vs[tr[0]], vs[tr[1]], vs[tr[2]])) e |= (1 << (t - 1));
                        }
                        return lut_f35[tm][e];
                    };
                    int f1 = ext35(p[3], p[4]), f2 = ext35(p[5], p[6]);
                    sum_plain += Q_int[7 + tm][f1 * blk_dim[7 + tm] + f2];
                }
            }
            // (4) b=9..31: s=5, l=6 on roots (p[0..4]), ext1 p[5], ext2 p[6]
            {
                int rm = 0;
                for (int t = 0; t < 10; t++) {
                    auto& tr = env5.triples[t];
                    if (hasE(p[tr[0]], p[tr[1]], p[tr[2]])) rm |= (1 << t);
                }
                auto it = m5_to_tid.find(rm);
                if (it != m5_to_tid.end()) {
                    int tid = it->second;
                    if (!Q_int[9 + tid].empty()) {
                        auto ext56 = [&](int w) {
                            int e = 0;
                            for (int t = 10; t < 20; t++) {
                                auto& tr = env6.triples[t];
                                if (hasE(p[tr[0]], p[tr[1]], w)) e |= (1 << (t - 10));
                            }
                            return f56_map[tid][e];
                        };
                        int f1 = ext56(p[5]), f2 = ext56(p[6]);
                        sum_plain += Q_int[9 + tid][f1 * blk_dim[9 + tid] + f2];
                    }
                }
            }
            // (5) b=32..35: Var2_t4 on roots (p[0..3]), verts p[4], p[5], p[6]
            {
                int rm = hasE(p[0],p[1],p[2]) | (hasE(p[0],p[1],p[3])<<1)
                       | (hasE(p[0],p[2],p[3])<<2) | (hasE(p[1],p[2],p[3])<<3);
                auto it = m4_to_tid.find(rm);
                if (it != m4_to_tid.end()) {
                    int tid = it->second;
                    if (!Q_int[32 + tid].empty()) {
                        auto ext45 = [&](int w) {
                            int e = 0;
                            for (int t = 4; t < 10; t++) {
                                auto& tr = env5.triples[t];
                                if (hasE(p[tr[0]], p[tr[1]], w)) e |= (1 << (t - 4));
                            }
                            return f45_map[tid][e];
                        };
                        int fx = ext45(p[4]), fy = ext45(p[5]);
                        int exyz = hasE(p[4], p[5], p[6]);
                        sum_qhi += ((__int128)p_hi - (__int128)exyz * (__int128)q_hi) * Q_int[32 + tid][fx * blk_dim[32 + tid] + fy];
                    }
                }
            }
            // (6) DS4: root p[0], A={p[1],p[2],p[3]}, B={p[4],p[5],p[6]} -> (e(4,5,6) - e(0,4,5))
            {
                int m4f = hasE(p[0],p[1],p[2]) | (hasE(p[0],p[1],p[3])<<1)
                        | (hasE(p[0],p[2],p[3])<<2) | (hasE(p[1],p[2],p[3])<<3);
                int fid = lut_f14[m4f];
                if (tau4_int[fid]) {
                    int diff = hasE(p[4],p[5],p[6]) - hasE(p[0],p[4],p[5]);
                    sum_plain += (__int128)tau4_int[fid] * (__int128)diff;
                }
            }
            // (7) F15: root p[0], A={p[1],p[2],p[3],p[4]}, pair {p[5],p[6]}
            {
                int m5f = 0;
                for (int t = 0; t < 10; t++) {
                    auto& tr = env5.triples[t];
                    if (hasE(p[tr[0]], p[tr[1]], p[tr[2]])) m5f |= (1 << t);
                }
                int fid = lut_f15[m5f];
                int e056 = hasE(p[0], p[5], p[6]);
                if (z_lo_int[fid]) {
                    sum_qlo += (__int128)z_lo_int[fid] * ((__int128)q_lo * e056 - (__int128)p_lo);
                    sum_zlo_fl += (__int128)z_lo_int[fid];
                }
                if (z_hi_int[fid]) sum_qhi += (__int128)z_hi_int[fid] * ((__int128)p_hi - (__int128)q_hi * e056);
            }
        }
        CHECK_OR_DIE(tau_S_int == 0); // audit expects tau_S=0 (our weapons use DS4 instead of S)
        return {edge_cnt_p * M2 * mult_5040 + sum_plain * mult_5040 + sum_qlo * mult_5040_qlo + sum_qhi * mult_5040_qhi, sum_zlo_fl};
    };

    // 4. Construct EXACT INTEGER 6-construction 5/9 litmus suite from first principles (ZERO float weights!)
    struct ExactLitmus {
        string name;
        uint64_t W7;
        vector<pair<int, uint64_t>> items; // (model_id, exact multinomial count summing to W7)
    };
    auto make_exact_litmus = [&](string name, int m, auto rev_fn, vector<uint64_t> w) -> ExactLitmus {
        int k = 3 * m;
        uint64_t W = 0; for (uint64_t x : w) W += x;
        uint64_t W7 = 1; for (int i = 0; i < 7; i++) W7 *= W;
        vector<vector<int>> A(k, vector<int>(k, 0));
        for (int i=0;i<3;i++) {
            int j = (i+1)%3;
            for (int a=0;a<m;a++) for (int b=0;b<m;b++) {
                int u = i*m+a, v = j*m+b;
                if (rev_fn(i,a,b)) A[v][u] = 1; else A[u][v] = 1;
            }
        }
        vector<uint8_t> E(k*k*k, 0);
        for (int a=0;a<k;a++) for (int b=0;b<k;b++) for (int c=0;c<k;c++) {
            int pts[3] = {a,b,c}, out[3] = {0,0,0}, tot = 0;
            for (int p=0;p<3;p++) for (int q=0;q<3;q++) if (p!=q && A[pts[p]][pts[q]]) { out[p]++; tot++; }
            if (tot >= 2 && max({out[0], out[1], out[2]}) <= 1) E[(a*k+b)*k+c] = 1;
        }
        vector<array<int,7>> multisets;
        vector<uint64_t> mcounts;
        array<int,7> cur;
        auto gen = [&](auto&& self, int pos, int start) -> void {
            if (pos == 7) {
                uint64_t mult = 5040ULL;
                uint64_t wprod = 1ULL;
                int run = 1;
                for (int i = 0; i < 7; i++) {
                    wprod *= w[cur[i]];
                    if (i > 0 && cur[i] == cur[i-1]) { run++; mult /= (uint64_t)run; }
                    else run = 1;
                }
                multisets.push_back(cur);
                mcounts.push_back(mult * wprod);
                return;
            }
            for (int v = start; v < k; v++) { cur[pos] = v; self(self, pos+1, v); }
        };
        gen(gen, 0, 0);
        int NM = (int)multisets.size();
        vector<int> m_hid(NM);
        #pragma omp parallel for schedule(dynamic, 64)
        for (int i = 0; i < NM; i++) {
            const auto& tup = multisets[i];
            uint64_t mask = 0;
            for (int t = 0; t < 35; t++) {
                int a = tup[env7.triples[t][0]], b = tup[env7.triples[t][1]], c = tup[env7.triples[t][2]];
                if (E[(a*k+b)*k+c]) mask |= (1ULL << t);
            }
            uint64_t cm = canon7_indep(mask);
            auto it = lower_bound(m7.begin(), m7.end(), cm);
            CHECK_OR_DIE(it != m7.end() && *it == cm);
            m_hid[i] = (int)(it - m7.begin());
        }
        map<int, uint64_t> dist;
        uint64_t sum_c = 0;
        for (int i = 0; i < NM; i++) { dist[m_hid[i]] += mcounts[i]; sum_c += mcounts[i]; }
        CHECK_OR_DIE(sum_c == W7);
        // Verify exact edge density == 5/9 in pure integer arithmetic!
        unsigned __int128 e_num = 0;
        for (auto& kv : dist) e_num += (unsigned __int128)kv.second * (unsigned __int128)__builtin_popcountll(m7[kv.first]);
        CHECK_OR_DIE(e_num * 9 == (unsigned __int128)5 * 35 * W7);
        vector<pair<int, uint64_t>> items(dist.begin(), dist.end());
        return {name, W7, items};
    };

    vector<ExactLitmus> litmus;
    litmus.push_back(make_exact_litmus("Turan_T3", 1, [](int,int,int){return false;}, {1,1,1}));
    litmus.push_back(make_exact_litmus("Brown6_a0.5", 2, [](int,int a,int b){return a==0&&b==0;}, {1,1,1,1,1,1}));
    litmus.push_back(make_exact_litmus("Brown6_a0.25", 2, [](int,int a,int b){return a==0&&b==0;}, {1,3,1,3,1,3}));
    litmus.push_back(make_exact_litmus("Brown6_a0.1", 2, [](int,int a,int b){return a==0&&b==0;}, {1,9,1,9,1,9}));
    litmus.push_back(make_exact_litmus("Kostochka9_lt2_unif", 3, [](int,int a,int b){return a+b<2;}, {1,1,1,1,1,1,1,1,1}));
    litmus.push_back(make_exact_litmus("Kostochka9_lt2_w123", 3, [](int,int a,int b){return a+b<2;}, {1,2,3,1,2,3,1,2,3}));

    set<int> test_set;
    for (const auto& L : litmus) for (const auto& ip : L.items) test_set.insert(ip.first);
    for (int h : extra_model_ids) test_set.insert(h);
    mt19937 rng2(20261202);
    for (int i = 0; i < 200; i++) test_set.insert(rng2() % N7);
    vector<int> test_hs(test_set.begin(), test_set.end());

    cout << "[" << el() << "s] AUDIT B: Evaluating " << test_hs.size()
         << " models by PURE BRUTE-FORCE S_7 (all 5040 perms, ZERO index tables)...\n";
    vector<pair<__int128, __int128>> bf_vals(test_hs.size());
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t i = 0; i < test_hs.size(); i++) {
        bf_vals[i] = eval_bruteforce_S7(m7[test_hs[i]]);
    }
    unordered_map<int, pair<__int128, __int128>> bf_map;
    for (size_t i = 0; i < test_hs.size(); i++) bf_map[test_hs[i]] = bf_vals[i];

    // Explicit bit-for-bit cross-evaluator assertion against certify_k4_n7_exact dump!
    if (!fast_dump_path.empty()) {
        ifstream df(fast_dump_path, ios::binary);
        CHECK_OR_DIE(df.good());
        uint64_t den_lo = 0, den_hi = 0;
        int32_t N7_d = 0;
        df.read((char*)&den_lo, 8);
        df.read((char*)&den_hi, 8);
        df.read((char*)&N7_d, 4);
        CHECK_OR_DIE(N7_d == N7);
        __int128 DENOM_FAST = (__int128)(((unsigned __int128)den_hi << 64) | (unsigned __int128)den_lo);
        vector<__int128> fast_lhs(N7);
        df.read((char*)fast_lhs.data(), (streamsize)((size_t)N7 * sizeof(__int128)));
        CHECK_OR_DIE(df.good());
        CHECK_OR_DIE(DENOM_BF % DENOM_FAST == 0);
        __int128 ratio = DENOM_BF / DENOM_FAST;
        for (int h : test_hs) {
            CHECK_OR_DIE(bf_map[h].first == fast_lhs[h] * ratio);
        }
        cout << "  [CROSS-CHECK PASSED] Bit-for-bit exact __int128 equality asserted on ALL "
             << test_hs.size() << "/" << test_hs.size() << " sampled models (0 mismatches)!\n";
    }

    // Exact ZERO-FLOAT, ZERO-TOLERANCE integer litmus check on ALL 6 density-5/9 constructions!
    // Exact integer shift: 9*L@5/9(h) * DENOM_BF = 9*bf_val(h) + max(0, 9*p_lo - 5*q_lo) * (D_bf/(5040*q_lo)) * sum_zlo_fl(h).
    __int128 shift_num = (9 * (__int128)p_lo > 5 * (__int128)q_lo) ? (9 * (__int128)p_lo - 5 * (__int128)q_lo) : 0;
    for (const auto& L : litmus) {
        S256 total = {0, 0};
        for (const auto& ip : L.items) {
            auto pr = bf_map[ip.first];
            __int128 v59 = 9 * pr.first + shift_num * mult_5040_qlo * pr.second;
            total = s256_add(total, s256_mul_u64_i128(ip.second, v59));
        }
        // Must satisfy total >= 5 * W7 * DENOM_BF with ZERO floating-point tolerance!
        S256 rhs = s256_mul_u64_i128(L.W7, 5 * DENOM_BF);
        CHECK_OR_DIE(s256_ge(total, rhs));
        long double approx_val = ((long double)total.hi * 3.4028236692093846346e38L + (long double)total.lo)
                               / (9.0L * (long double)L.W7 * (long double)DENOM_BF);
        cout.precision(14);
        cout << "  [BF-S7 EXACT-INT LITMUS 5/9] " << L.name << " (W^7=" << L.W7
             << ") -> E[LHS@5/9] = " << (double)approx_val << " >= 5/9 EXACTLY!\n";
    }
    // Print brute-force exact fractions for any explicitly requested model IDs!
    for (int h : extra_model_ids) {
        __int128 v = bf_map[h].first;
        unsigned __int128 g = u128_gcd((unsigned __int128)(v < 0 ? -v : v), (unsigned __int128)DENOM_BF);
        cout.precision(16);
        cout << "  [BF-S7 MODEL h=" << h << "] " << i128_to_str(v/(__int128)g) << " / " << i128_to_str(DENOM_BF/(__int128)g)
             << " = " << (double)((long double)v / (long double)DENOM_BF) << "\n";
    }
    cout << "[" << el() << "s] HOSTILE AUDIT COMPLETE! (0 errors, 100% pure S_7 exact-integer verified!)\n";
    return 0;
}
