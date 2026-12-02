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
#include <cmath>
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

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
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

uint64_t canon_small(const Env& env, uint64_t m) {
    int n = env.n;
    int p[8]; for (int i=0;i<n;i++) p[i]=i;
    uint64_t best = UINT64_MAX;
    do {
        uint64_t nm = 0;
        for (int t=0;t<env.nt;t++) if ((m>>t)&1ULL) {
            auto& tr = env.triples[t];
            nm |= (1ULL << env.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
        }
        if (nm < best) best = nm;
    } while (next_permutation(p, p+n));
    return best;
}

// 100% EXACT canonicalization for n=7 using isomorphism-invariant vertex partitioning!
// Invariant for vertex v: (deg(v), sorted 6-tuple of codeg(v, u) for u!=v, count of 3-edge 4-sets containing v).
// Permutes ONLY within equal-invariant blocks, taking the minimum bitmask over ALL invariant-respecting labelings.
// Mathematically guaranteed: canon7(G1) == canon7(G2) <==> G1 is isomorphic to G2!
static Env G_ENV7(7);

inline uint64_t canon7_exact(uint64_t m) {
    uint8_t deg[7] = {0};
    uint8_t cod[7][7] = {{0}};
    for (int t = 0; t < 35; t++) {
        if ((m >> t) & 1ULL) {
            const auto& tr = G_ENV7.triples[t];
            int a = tr[0], b = tr[1], c = tr[2];
            deg[a]++; deg[b]++; deg[c]++;
            cod[a][b]++; cod[b][a]++;
            cod[a][c]++; cod[c][a]++;
            cod[b][c]++; cod[c][b]++;
        }
    }
    // Count 3-edge 4-sets containing each vertex (100% invariant)
    uint8_t q3[7] = {0};
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++) {
        int ec = ((m>>G_ENV7.tidx[a][b][c])&1ULL) + ((m>>G_ENV7.tidx[a][b][d])&1ULL)
               + ((m>>G_ENV7.tidx[a][c][d])&1ULL) + ((m>>G_ENV7.tidx[b][c][d])&1ULL);
        if (ec == 3) { q3[a]++; q3[b]++; q3[c]++; q3[d]++; }
    }
    uint64_t sig[7];
    int ord[7] = {0,1,2,3,4,5,6};
    for (int v=0; v<7; v++) {
        uint8_t cs[6]; int k=0;
        for (int u=0; u<7; u++) if (u != v) cs[k++] = cod[v][u];
        sort(cs, cs+6);
        uint64_t s = ((uint64_t)deg[v] << 32) | ((uint64_t)q3[v] << 24);
        for (int i=0;i<6;i++) s |= ((uint64_t)cs[i] << (4*i));
        sig[v] = s;
    }
    sort(ord, ord+7, [&](int a, int b){ return sig[a] < sig[b]; });

    // Identify contiguous equal-sig blocks
    int bstart[7], bend[7], nb = 0;
    for (int i=0; i<7; ) {
        int j = i + 1;
        while (j < 7 && sig[ord[j]] == sig[ord[i]]) j++;
        bstart[nb] = i; bend[nb] = j; nb++;
        i = j;
    }
    // Sort within each block so next_permutation covers all block permutations
    for (int b=0; b<nb; b++) sort(ord + bstart[b], ord + bend[b]);

    // Extract active triples once for super fast remapping
    int active_t[35][3], nact = 0;
    for (int t=0; t<35; t++) if ((m >> t) & 1ULL) {
        active_t[nact][0] = G_ENV7.triples[t][0];
        active_t[nact][1] = G_ENV7.triples[t][1];
        active_t[nact][2] = G_ENV7.triples[t][2];
        nact++;
    }

    uint64_t best = UINT64_MAX;
    int invp[7];
    auto recurse = [&](auto&& self, int bi) -> void {
        if (bi == nb) {
            // ord[new_pos] = old_v  ==> invp[old_v] = new_pos
            for (int pos=0; pos<7; pos++) invp[ord[pos]] = pos;
            uint64_t nm = 0;
            for (int k=0; k<nact; k++) {
                nm |= (1ULL << G_ENV7.tidx[invp[active_t[k][0]]][invp[active_t[k][1]]][invp[active_t[k][2]]]);
            }
            if (nm < best) best = nm;
            return;
        }
        int s = bstart[bi], e = bend[bi];
        do {
            self(self, bi + 1);
        } while (next_permutation(ord + s, ord + e));
    };
    recurse(recurse, 0);
    return best;
}

int main() {
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(omp_get_max_threads());
    auto T0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); };

    // 1. Enumerate n = 4, 5, 6
    vector<uint64_t> m4, m5, m6;
    vector<uint64_t> prev = {0, 1};
    for (int n = 4; n <= 6; n++) {
        Env env(n);
        int nt_prev = (n-1)*(n-2)*(n-3)/6;
        int nnew = env.nt - nt_prev;
        vector<array<int,4>> new_quads;
        for (int a=0;a<n-1;a++) for (int b=a+1;b<n-1;b++) for (int c=b+1;c<n-1;c++)
            new_quads.push_back({env.tidx[a][b][c], env.tidx[a][b][n-1], env.tidx[a][c][n-1], env.tidx[b][c][n-1]});
        set<uint64_t> cur;
        for (uint64_t base : prev) {
            for (uint64_t ext = 0; ext < (1ULL << nnew); ext++) {
                uint64_t m = base | (ext << nt_prev);
                bool ok = true;
                for (auto& q : new_quads)
                    if (((m>>q[0])&1ULL) && ((m>>q[1])&1ULL) && ((m>>q[2])&1ULL) && ((m>>q[3])&1ULL)) { ok=false; break; }
                if (ok) cur.insert(canon_small(env, m));
            }
        }
        prev.assign(cur.begin(), cur.end());
        if (n == 4) m4 = prev;
        if (n == 5) m5 = prev;
        if (n == 6) m6 = prev;
        cout << "[" << elapsed() << "s] n=" << n << ": " << prev.size() << " models\n";
    }
    CHECK_OR_DIE(m4.size() == 4 && m5.size() == 23 && m6.size() == 964);
    int N6 = (int)m6.size();

    // Build fast n=6 canonical lookup map (using exact S_6 canon on 6-subgraphs later)
    unordered_map<uint64_t, int> id6;
    for (int i=0;i<N6;i++) id6[m6[i]] = i;

    // 2. Enumerate ALL n = 7 K_4^(3)-free models in parallel!
    // For each H6 in m6, vertex 6 adds 15 triples (bits 20..34).
    // Precompute bit index in ext (0..14) for pair {a,b} (0<=a<b<6):
    Env env6(6);
    int ext_bit[6][6];
    for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) ext_bit[a][b] = ext_bit[b][a] = G_ENV7.tidx[a][b][6] - 20;

    vector<vector<uint64_t>> thread_models(omp_get_max_threads());
    #pragma omp parallel for schedule(dynamic, 4)
    for (int h6 = 0; h6 < N6; h6++) {
        int tid = omp_get_thread_num();
        uint64_t base = m6[h6];
        // Collect forbidden 3-bit masks on ext (0..32767)
        uint32_t forb[20]; int nf = 0;
        for (int t = 0; t < 20; t++) if ((base >> t) & 1ULL) {
            auto& tr = env6.triples[t];
            forb[nf++] = (1U << ext_bit[tr[0]][tr[1]]) | (1U << ext_bit[tr[0]][tr[2]]) | (1U << ext_bit[tr[1]][tr[2]]);
        }
        auto& out_vec = thread_models[tid];
        for (uint32_t ext = 0; ext < 32768U; ext++) {
            bool ok = true;
            for (int f = 0; f < nf; f++) if ((ext & forb[f]) == forb[f]) { ok = false; break; }
            if (!ok) continue;
            uint64_t m = base | ((uint64_t)ext << 20);
            out_vec.push_back(canon7_exact(m));
        }
    }
    cout << "[" << elapsed() << "s] Merging thread lists...\n";
    vector<uint64_t> m7;
    size_t tot_raw = 0;
    for (auto& v : thread_models) tot_raw += v.size();
    m7.reserve(tot_raw);
    for (auto& v : thread_models) { m7.insert(m7.end(), v.begin(), v.end()); v.clear(); v.shrink_to_fit(); }
    sort(m7.begin(), m7.end());
    m7.erase(unique(m7.begin(), m7.end()), m7.end());
    int N7 = (int)m7.size();
    cout << "[" << elapsed() << "s] EXACT N7 = " << N7 << " (expected 1295600)!\n";
    CHECK_OR_DIE(N7 == 1295600);

    // Hostile self-audit on models7: K4-freeness on ALL 1,295,600 + random S_7 canonicalization invariance on 5,000!
    int bad_k4 = 0;
    #pragma omp parallel for reduction(+:bad_k4)
    for (int h = 0; h < N7; h++) {
        if (!G_ENV7.is_k4_free(m7[h])) bad_k4++;
    }
    CHECK_OR_DIE(bad_k4 == 0);
    {
        mt19937 rng(20261201);
        for (int it = 0; it < 5000; it++) {
            int h = rng() % N7;
            uint64_t H = m7[h];
            int p[7] = {0,1,2,3,4,5,6};
            shuffle(p, p+7, rng);
            uint64_t pm = 0;
            for (int t=0;t<35;t++) if ((H>>t)&1ULL) {
                auto& tr = G_ENV7.triples[t];
                pm |= (1ULL << G_ENV7.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
            }
            CHECK_OR_DIE(canon7_exact(pm) == H);
        }
    }
    cout << "[" << elapsed() << "s] Hostile audit PASSED (0 K4s across 1,295,600; 5,000/5,000 S_7 canon invariance)!\n";

    // 3. Precompute small lookup tables for O(1) index construction!
    // (a) 4-vertex canonicalization: canon4_tid[16], canon4_perm[16][4] (old_pos -> root_pos? Store root_v[r] = index in U[0..3]!)
    Env env4(4), env5(5);
    int canon4_tid[16]; int canon4_inv[16][4]; // U[canon4_inv[mask][r]] is root r (0..3) inducing m4[tid]!
    fill(canon4_tid, canon4_tid+16, -1);
    for (int mask = 0; mask < 15; mask++) {
        int p[4] = {0,1,2,3};
        do {
            // p[r] = vertex in U assigned to root r
            uint64_t nm = 0;
            for (int t=0;t<4;t++) {
                auto& tr = env4.triples[t];
                if ((mask >> env4.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]) & 1) nm |= (1ULL << t);
            }
            auto it = find(m4.begin(), m4.end(), nm);
            if (it != m4.end()) {
                canon4_tid[mask] = (int)(it - m4.begin());
                for (int r=0;r<4;r++) canon4_inv[mask][r] = p[r];
                break;
            }
        } while (next_permutation(p, p+4));
        CHECK_OR_DIE(canon4_tid[mask] >= 0);
    }

    // (b) 5-vertex canonicalization: canon5_tid[1024], canon5_inv[1024][5]
    vector<int> canon5_tid(1024, -1);
    vector<array<int,5>> canon5_inv(1024);
    for (int mask = 0; mask < 1024; mask++) {
        if (!env5.is_k4_free(mask)) continue;
        int p[5] = {0,1,2,3,4};
        do {
            uint64_t nm = 0;
            for (int t=0;t<10;t++) {
                auto& tr = env5.triples[t];
                if ((mask >> env5.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]) & 1) nm |= (1ULL << t);
            }
            auto it = find(m5.begin(), m5.end(), nm);
            if (it != m5.end()) {
                canon5_tid[mask] = (int)(it - m5.begin());
                for (int r=0;r<5;r++) canon5_inv[mask][r] = p[r];
                break;
            }
        } while (next_permutation(p, p+5));
        CHECK_OR_DIE(canon5_tid[mask] >= 0);
    }

    // (c) s=1, l=4 flags (NF14 = 7): f14_map[16]
    int f14_map[16]; fill(f14_map, f14_map+16, -1);
    vector<uint64_t> f14_list;
    {
        set<uint64_t> s;
        auto cf14 = [&](uint64_t m) {
            int p[4]={0,1,2,3}; uint64_t best=UINT64_MAX;
            do {
                uint64_t nm=0;
                for (int t=0;t<4;t++) if ((m>>t)&1ULL) {
                    auto& tr = env4.triples[t];
                    nm |= (1ULL << env4.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
                }
                if (nm < best) best = nm;
            } while(next_permutation(p+1,p+4));
            return best;
        };
        for (int m=0;m<15;m++) s.insert(cf14(m));
        f14_list.assign(s.begin(), s.end());
        CHECK_OR_DIE(f14_list.size() == 7);
        for (int m=0;m<15;m++) {
            uint64_t c = cf14(m);
            f14_map[m] = (int)(find(f14_list.begin(), f14_list.end(), c) - f14_list.begin());
        }
    }

    // (d) 1-flags on 5 vertices F^1_5 (root=0, non-roots=1..4): f15_map[1024]
    vector<int> f15_map(1024, -1);
    vector<uint64_t> f15_list;
    {
        set<uint64_t> s;
        auto cf15 = [&](uint64_t m) {
            int p[5]={0,1,2,3,4}; uint64_t best=UINT64_MAX;
            do {
                uint64_t nm=0;
                for (int t=0;t<10;t++) if ((m>>t)&1ULL) {
                    auto& tr = env5.triples[t];
                    nm |= (1ULL << env5.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
                }
                if (nm < best) best = nm;
            } while(next_permutation(p+1,p+5));
            return best;
        };
        for (int m=0;m<1024;m++) if (env5.is_k4_free(m)) s.insert(cf15(m));
        f15_list.assign(s.begin(), s.end());
        for (int m=0;m<1024;m++) if (env5.is_k4_free(m)) {
            uint64_t c = cf15(m);
            f15_map[m] = (int)(find(f15_list.begin(), f15_list.end(), c) - f15_list.begin());
        }
    }
    int NF15 = (int)f15_list.size();
    cout << "[" << elapsed() << "s] NF15 (1-flags on 5 verts) = " << NF15 << "\n";

    // (e) s=3, l=5 flags (2 types: tm=0 [236], tm=1 [191]) + Aut(sigma3) = S_3 (6 perms)
    int f35_map[2][512];
    int nf35[2];
    vector<vector<int>> aut35[2]; // aut35[tm][g][i]
    for (int tm=0; tm<2; tm++) {
        fill(f35_map[tm], f35_map[tm]+512, -1);
        auto cf35 = [&](uint64_t m) {
            // swap non-roots 3 and 4
            int p0[5]={0,1,2,3,4}, p1[5]={0,1,2,4,3};
            uint64_t m1 = 0;
            for (int t=0;t<10;t++) if ((m>>t)&1ULL) {
                auto& tr = env5.triples[t];
                m1 |= (1ULL << env5.tidx[p1[tr[0]]][p1[tr[1]]][p1[tr[2]]]);
            }
            return min(m, m1);
        };
        set<uint64_t> fls;
        for (int ext=0; ext<512; ext++) {
            uint64_t m = (uint64_t)tm | ((uint64_t)ext << 1);
            if (env5.is_k4_free(m)) fls.insert(cf35(m));
        }
        vector<uint64_t> flvec(fls.begin(), fls.end());
        nf35[tm] = (int)flvec.size();
        unordered_map<uint64_t,int> flid;
        for (int i=0;i<nf35[tm];i++) flid[flvec[i]] = i;
        for (int ext=0; ext<512; ext++) {
            uint64_t m = (uint64_t)tm | ((uint64_t)ext << 1);
            if (env5.is_k4_free(m)) f35_map[tm][ext] = flid[cf35(m)];
        }
        int p[5]={0,1,2,3,4};
        do {
            vector<int> perm(nf35[tm]);
            for (int i=0;i<nf35[tm];i++) {
                uint64_t m = flvec[i], nm = 0;
                for (int t=0;t<10;t++) if ((m>>t)&1ULL) {
                    auto& tr = env5.triples[t];
                    nm |= (1ULL << env5.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
                }
                perm[i] = flid[cf35(nm)];
            }
            aut35[tm].push_back(move(perm));
        } while (next_permutation(p, p+3));
    }
    CHECK_OR_DIE(nf35[0] == 236 && nf35[1] == 191);
    cout << "[" << elapsed() << "s] s=3 l=5 dims: " << nf35[0] << ", " << nf35[1] << "\n";

    // (f) s=4, l=5 flags (4 types: 64, 56, 50, 45) for BOTH Var2_t4 AND Aut(tau4)!
    int f45_map[4][64];
    int nf45[4];
    vector<vector<int>> aut45[4];
    for (int tid=0; tid<4; tid++) {
        fill(f45_map[tid], f45_map[tid]+64, -1);
        vector<int> vext;
        for (int ext=0; ext<64; ext++) {
            uint64_t m = m4[tid] | ((uint64_t)ext << 4);
            if (env5.is_k4_free(m)) {
                f45_map[tid][ext] = (int)vext.size();
                vext.push_back(ext);
            }
        }
        nf45[tid] = (int)vext.size();
        int p[5] = {0,1,2,3,4};
        do {
            uint64_t rm = 0;
            for (int t=0;t<4;t++) if ((m4[tid]>>t)&1ULL) {
                auto& tr = env4.triples[t];
                rm |= (1ULL << env4.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
            }
            if (rm == m4[tid]) {
                vector<int> perm(nf45[tid]);
                for (int i=0;i<nf45[tid];i++) {
                    uint64_t m = m4[tid] | ((uint64_t)vext[i] << 4);
                    uint64_t nm = 0;
                    for (int t=4;t<10;t++) if ((m>>t)&1ULL) {
                        auto& tr = env5.triples[t];
                        nm |= (1ULL << (env5.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]] - 4));
                    }
                    perm[i] = f45_map[tid][nm];
                }
                aut45[tid].push_back(move(perm));
            }
        } while (next_permutation(p, p+4));
    }
    CHECK_OR_DIE(nf45[0]==64 && nf45[1]==56 && nf45[2]==50 && nf45[3]==45);

    // (g) s=5, l=6 flags (23 types, dims 483..1024) + Aut(sigma5)!
    vector<array<int,1024>> f56_map(23);
    int nf56[23];
    vector<vector<int>> aut56[23];
    for (int tid=0; tid<23; tid++) {
        f56_map[tid].fill(-1);
        vector<int> vext;
        for (int ext=0; ext<1024; ext++) {
            uint64_t m = m5[tid] | ((uint64_t)ext << 10);
            if (env6.is_k4_free(m)) {
                f56_map[tid][ext] = (int)vext.size();
                vext.push_back(ext);
            }
        }
        nf56[tid] = (int)vext.size();
        int p[6] = {0,1,2,3,4,5};
        do {
            uint64_t rm = 0;
            for (int t=0;t<10;t++) if ((m5[tid]>>t)&1ULL) {
                auto& tr = env5.triples[t];
                rm |= (1ULL << env5.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
            }
            if (rm == m5[tid]) {
                vector<int> perm(nf56[tid]);
                for (int i=0;i<nf56[tid];i++) {
                    uint64_t m = m5[tid] | ((uint64_t)vext[i] << 10);
                    uint64_t nm = 0;
                    for (int t=10;t<20;t++) if ((m>>t)&1ULL) {
                        auto& tr = env6.triples[t];
                        nm |= (1ULL << (env6.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]] - 10));
                    }
                    perm[i] = f56_map[tid][nm];
                }
                aut56[tid].push_back(move(perm));
            }
        } while (next_permutation(p, p+5));
    }
    cout << "[" << elapsed() << "s] s=5 l=6 dims: min=" << *min_element(nf56, nf56+23)
         << " max=" << *max_element(nf56, nf56+23) << "\n";

    // 4. Allocate & populate ALL n=7 index tables in parallel (20 cores)!
    cout << "[" << elapsed() << "s] Building n=7 index tables across 1,295,600 models...\n";
    vector<uint8_t> edge_cnt(N7);
    vector<uint16_t> del6((size_t)N7 * 7);
    vector<uint8_t> A_s1((size_t)N7 * 28, 0);
    vector<uint32_t> pack_s3((size_t)N7 * 105);
    vector<uint32_t> pack_s5((size_t)N7 * 21);
    vector<int16_t> DS4((size_t)N7 * 7, 0);
    vector<uint8_t> flatF5((size_t)N7 * NF15, 0);
    vector<uint8_t> degF5((size_t)N7 * NF15, 0);
    vector<uint32_t> pack_var4((size_t)N7 * 35);

    // Precompute subset combinations for fast inner loops!
    // (i) 7 deletions of 1 vertex
    int del_verts[7][6];
    for (int skip=0;skip<7;skip++) { int k=0; for (int v=0;v<7;v++) if (v!=skip) del_verts[skip][k++]=v; }
    // (ii) 10 unordered splits of 6 vertices into two 3-sets (fix first element 0 in A!)
    int splits33[10][6]; int ns33 = 0;
    for (int a=1;a<6;a++) for (int b=a+1;b<6;b++) {
        splits33[ns33][0]=0; splits33[ns33][1]=a; splits33[ns33][2]=b;
        int k=3; for (int c=1;c<6;c++) if (c!=a && c!=b) splits33[ns33][k++]=c;
        ns33++;
    }
    CHECK_OR_DIE(ns33 == 10);
    // (iii) 35 3-subsets + 4 remaining vertices + 3 unordered pair-splits of 4 remaining
    int comb3[35][7]; int nc3 = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) {
        comb3[nc3][0]=a; comb3[nc3][1]=b; comb3[nc3][2]=c;
        int k=3; for (int v=0;v<7;v++) if (v!=a&&v!=b&&v!=c) comb3[nc3][k++]=v;
        nc3++;
    }
    int pair_splits4[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    // (iv) 35 4-subsets + 3 remaining vertices
    int comb4[35][7]; int nc4 = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++) {
        comb4[nc4][0]=a; comb4[nc4][1]=b; comb4[nc4][2]=c; comb4[nc4][3]=d;
        int k=4; for (int v=0;v<7;v++) if (v!=a&&v!=b&&v!=c&&v!=d) comb4[nc4][k++]=v;
        nc4++;
    }
    // (v) 21 5-subsets + 2 remaining vertices
    int comb5[21][7]; int nc5 = 0;
    for (int x=0;x<7;x++) for (int y=x+1;y<7;y++) {
        int k=0; for (int v=0;v<7;v++) if (v!=x&&v!=y) comb5[nc5][k++]=v;
        comb5[nc5][5]=x; comb5[nc5][6]=y;
        nc5++;
    }
    // (vi) 15 4-subsets of 6 non-roots + 2 remaining
    int comb6_4[15][6]; int nc64 = 0;
    for (int x=0;x<6;x++) for (int y=x+1;y<6;y++) {
        int k=0; for (int v=0;v<6;v++) if (v!=x&&v!=y) comb6_4[nc64][k++]=v;
        comb6_4[nc64][4]=x; comb6_4[nc64][5]=y;
        nc64++;
    }
    // (vii) 20 3-subsets of 6 non-roots + 3 remaining (for DS4!)
    int comb6_3[20][6]; int nc63 = 0;
    for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) {
        comb6_3[nc63][0]=a; comb6_3[nc63][1]=b; comb6_3[nc63][2]=c;
        int k=3; for (int v=0;v<6;v++) if (v!=a&&v!=b&&v!=c) comb6_3[nc63][k++]=v;
        nc63++;
    }

    // Fast canonicalizer for n=6 (exact S_6 using degree-partitioning? S_6 has 720 perms, let's do exact degree-partition canon6!)
    // Actually we need canon6(m6) to match id6[canon_small(env6, m6)]!
    // Wait: m6 was built with canon_small(env6, m) (lex-min over ALL 720 perms).
    // Even simpler: compute a tiny fast exact lex-min S_6? 1,295,600 * 7 = 9.07M calls to canon6!
    // Wait: 9.07M * 720 perms would be 6.5B ops (~30s on 20 cores). Better: check 2^20 = 1,048,576?
    // OH!! 2^20 IS ONLY ONE MILLION!!
    // We can build a 1-MILLION-ENTRY O(1) LOOKUP TABLE `id6_lut[1 << 20]` (2 MB!!) in 0.1 SECONDS!!
    // WAIT A SECOND!! THAT MAKES `del6` LITERALLY ONE ARRAY ACCESS — 1000x FASTER!!
    vector<int16_t> id6_lut(1 << 20, -1);
    {
        vector<array<int,6>> p6;
        int p[6]={0,1,2,3,4,5};
        do { p6.push_back({p[0],p[1],p[2],p[3],p[4],p[5]}); } while(next_permutation(p,p+6));
        #pragma omp parallel for schedule(dynamic, 16)
        for (int h = 0; h < N6; h++) {
            uint64_t H = m6[h];
            for (auto& pr : p6) {
                uint32_t nm = 0;
                for (int t=0;t<20;t++) if ((H>>t)&1ULL) {
                    auto& tr = env6.triples[t];
                    nm |= (1U << env6.tidx[pr[tr[0]]][pr[tr[1]]][pr[tr[2]]]);
                }
                id6_lut[nm] = (int16_t)h;
            }
        }
    }
    cout << "[" << elapsed() << "s] Built 2MB O(1) id6_lut[1<<20]!\n";

    // Helper: triangle index for 0 <= i <= j < 7
    auto tri7 = [](int i, int j) { if (i > j) swap(i, j); return j*(j+1)/2 + i; };

    #pragma omp parallel for schedule(dynamic, 2048)
    for (int h = 0; h < N7; h++) {
        uint64_t H = m7[h];
        edge_cnt[h] = (uint8_t)__builtin_popcountll(H);

        // (1) del6[h][0..6]
        for (int skip = 0; skip < 7; skip++) {
            uint32_t sub = 0;
            const int* dv = del_verts[skip];
            for (int t = 0; t < 20; t++) {
                const auto& tr = env6.triples[t];
                if ((H >> G_ENV7.tidx[dv[tr[0]]][dv[tr[1]]][dv[tr[2]]]) & 1ULL) sub |= (1U << t);
            }
            int16_t idx6 = id6_lut[sub];
            // assert(idx6 >= 0);
            del6[(size_t)h * 7 + skip] = (uint16_t)idx6;
        }

        // (2) s=1, l=4 (7 roots x 10 splits = 70 pairs)
        uint8_t* a1 = &A_s1[(size_t)h * 28];
        for (int r = 0; r < 7; r++) {
            const int* nr = del_verts[r];
            for (int sp = 0; sp < 10; sp++) {
                int a0=nr[splits33[sp][0]], a1v=nr[splits33[sp][1]], a2=nr[splits33[sp][2]];
                int b0=nr[splits33[sp][3]], b1v=nr[splits33[sp][4]], b2=nr[splits33[sp][5]];
                int ma = ((H>>G_ENV7.tidx[r][a0][a1v])&1ULL)
                       | (((H>>G_ENV7.tidx[r][a0][a2])&1ULL)<<1)
                       | (((H>>G_ENV7.tidx[r][a1v][a2])&1ULL)<<2)
                       | (((H>>G_ENV7.tidx[a0][a1v][a2])&1ULL)<<3);
                int mb = ((H>>G_ENV7.tidx[r][b0][b1v])&1ULL)
                       | (((H>>G_ENV7.tidx[r][b0][b2])&1ULL)<<1)
                       | (((H>>G_ENV7.tidx[r][b1v][b2])&1ULL)<<2)
                       | (((H>>G_ENV7.tidx[b0][b1v][b2])&1ULL)<<3);
                int f1 = f14_map[ma], f2 = f14_map[mb];
                a1[tri7(f1, f2)]++;
            }
        }

        // (3) s=3, l=5 (35 3-subsets x 3 splits = 105 entries)
        uint32_t* ps3 = &pack_s3[(size_t)h * 105];
        int p3i = 0;
        for (int ci = 0; ci < 35; ci++) {
            int u0=comb3[ci][0], u1=comb3[ci][1], u2=comb3[ci][2];
            int tm = (int)((H >> G_ENV7.tidx[u0][u1][u2]) & 1ULL);
            const int* rem = &comb3[ci][3];
            for (int si = 0; si < 3; si++) {
                int a0=rem[pair_splits4[si][0]], a1v=rem[pair_splits4[si][1]];
                int b0=rem[pair_splits4[si][2]], b1v=rem[pair_splits4[si][3]];
                auto get_ext35 = [&](int x, int y) {
                    int vs[5] = {u0, u1, u2, x, y};
                    int e = 0;
                    for (int t = 1; t < 10; t++) {
                        const auto& tr = env5.triples[t];
                        if ((H >> G_ENV7.tidx[vs[tr[0]]][vs[tr[1]]][vs[tr[2]]]) & 1ULL) e |= (1 << (t - 1));
                    }
                    int fid = f35_map[tm][e];
                    CHECK_OR_DIE(fid >= 0 && fid < nf35[tm]);
                    return fid;
                };
                int f1 = get_ext35(a0, a1v);
                int f2 = get_ext35(b0, b1v);
                ps3[p3i++] = ((uint32_t)tm << 16) | ((uint32_t)f1 << 8) | (uint32_t)f2;
            }
        }

        // (4) s=5, l=6 (21 5-subsets)
        uint32_t* ps5 = &pack_s5[(size_t)h * 21];
        for (int ci = 0; ci < 21; ci++) {
            const int* U = comb5[ci];
            int x = U[5], y = U[6];
            int mask5 = 0;
            for (int t = 0; t < 10; t++) {
                const auto& tr = env5.triples[t];
                if ((H >> G_ENV7.tidx[U[tr[0]]][U[tr[1]]][U[tr[2]]]) & 1ULL) mask5 |= (1 << t);
            }
            int tid = canon5_tid[mask5];
            const auto& inv = canon5_inv[mask5];
            int rv[5] = {U[inv[0]], U[inv[1]], U[inv[2]], U[inv[3]], U[inv[4]]};
            int ex = 0, ey = 0;
            for (int t = 10; t < 20; t++) {
                const auto& tr = env6.triples[t]; // tr[2] == 5!
                int u = rv[tr[0]], v = rv[tr[1]];
                if ((H >> G_ENV7.tidx[u][v][x]) & 1ULL) ex |= (1 << (t - 10));
                if ((H >> G_ENV7.tidx[u][v][y]) & 1ULL) ey |= (1 << (t - 10));
            }
            int fx = f56_map[tid][ex], fy = f56_map[tid][ey];
            ps5[ci] = ((uint32_t)tid << 20) | ((uint32_t)fx << 10) | (uint32_t)fy;
        }

        // (5) Weapon 1A: Exact free Deg-Stat F^1_4 (7 flags, denom = 420)
        int16_t* ds4 = &DS4[(size_t)h * 7];
        for (int r = 0; r < 7; r++) {
            const int* nr = del_verts[r];
            for (int ci = 0; ci < 20; ci++) {
                int a0=nr[comb6_3[ci][0]], a1v=nr[comb6_3[ci][1]], a2=nr[comb6_3[ci][2]];
                int x0=nr[comb6_3[ci][3]], x1=nr[comb6_3[ci][4]], x2=nr[comb6_3[ci][5]];
                int m4f = ((H>>G_ENV7.tidx[r][a0][a1v])&1ULL)
                        | (((H>>G_ENV7.tidx[r][a0][a2])&1ULL)<<1)
                        | (((H>>G_ENV7.tidx[r][a1v][a2])&1ULL)<<2)
                        | (((H>>G_ENV7.tidx[a0][a1v][a2])&1ULL)<<3);
                int fid = f14_map[m4f];
                int exyz = (int)((H >> G_ENV7.tidx[x0][x1][x2]) & 1ULL);
                int de = (int)((H>>G_ENV7.tidx[r][x0][x1])&1ULL)
                       + (int)((H>>G_ENV7.tidx[r][x0][x2])&1ULL)
                       + (int)((H>>G_ENV7.tidx[r][x1][x2])&1ULL);
                ds4[fid] += (int16_t)(3 * exyz - de);
            }
        }

        // (6) Weapon 1B: Full 5-vertex Deg-Stat F^1_5 (NF15 flags, denom = 105)
        uint8_t* fl5 = &flatF5[(size_t)h * NF15];
        uint8_t* dg5 = &degF5[(size_t)h * NF15];
        for (int r = 0; r < 7; r++) {
            const int* nr = del_verts[r];
            for (int ci = 0; ci < 15; ci++) {
                int vs[5] = {r, nr[comb6_4[ci][0]], nr[comb6_4[ci][1]], nr[comb6_4[ci][2]], nr[comb6_4[ci][3]]};
                int x = nr[comb6_4[ci][4]], y = nr[comb6_4[ci][5]];
                int m5f = 0;
                for (int t = 0; t < 10; t++) {
                    const auto& tr = env5.triples[t];
                    if ((H >> G_ENV7.tidx[vs[tr[0]]][vs[tr[1]]][vs[tr[2]]]) & 1ULL) m5f |= (1 << t);
                }
                int fid = f15_map[m5f];
                fl5[fid]++;
                if ((H >> G_ENV7.tidx[r][x][y]) & 1ULL) dg5[fid]++;
            }
        }

        // (7) Weapon 2A: Var2_t4 (35 4-subsets -> packs (tid4, exyz, fx, fy, fz))
        uint32_t* pv4 = &pack_var4[(size_t)h * 35];
        for (int ci = 0; ci < 35; ci++) {
            const int* U = comb4[ci];
            int x = U[4], y = U[5], z = U[6];
            int mask4 = ((H>>G_ENV7.tidx[U[0]][U[1]][U[2]])&1ULL)
                      | (((H>>G_ENV7.tidx[U[0]][U[1]][U[3]])&1ULL)<<1)
                      | (((H>>G_ENV7.tidx[U[0]][U[2]][U[3]])&1ULL)<<2)
                      | (((H>>G_ENV7.tidx[U[1]][U[2]][U[3]])&1ULL)<<3);
            int tid4 = canon4_tid[mask4];
            const int* inv = canon4_inv[mask4];
            int rv[4] = {U[inv[0]], U[inv[1]], U[inv[2]], U[inv[3]]};
            auto get_ext45 = [&](int w) {
                int e = 0;
                for (int t = 4; t < 10; t++) {
                    const auto& tr = env5.triples[t]; // tr[2] == 4!
                    if ((H >> G_ENV7.tidx[rv[tr[0]]][rv[tr[1]]][w]) & 1ULL) e |= (1 << (t - 4));
                }
                return f45_map[tid4][e];
            };
            int fx = get_ext45(x), fy = get_ext45(y), fz = get_ext45(z);
            int exyz = (int)((H >> G_ENV7.tidx[x][y][z]) & 1ULL);
            pv4[ci] = ((uint32_t)tid4 << 19) | ((uint32_t)exyz << 18)
                    | ((uint32_t)fx << 12) | ((uint32_t)fy << 6) | (uint32_t)fz;
        }
    }
    cout << "[" << elapsed() << "s] Built ALL n=7 tables!\n";

    // 5. Exact algebraic row-sum self-audits across ALL 1,295,600 models!
    int err_audit = 0;
    #pragma omp parallel for reduction(+:err_audit)
    for (int h = 0; h < N7; h++) {
        // DS4 sum must be 0!
        int sds = 0; for (int f=0;f<7;f++) sds += DS4[(size_t)h*7 + f];
        if (sds != 0) err_audit++;
        // flatF5 sum must be 105, degF5 sum must be 3 * edge_cnt[h]!
        int sfl = 0, sdg = 0;
        for (int f=0;f<NF15;f++) { sfl += flatF5[(size_t)h*NF15 + f]; sdg += degF5[(size_t)h*NF15 + f]; }
        if (sfl != 105 || sdg != 3 * (int)edge_cnt[h]) err_audit++;
        // A_s1 sum must be 70!
        int sa1 = 0; for (int k=0;k<28;k++) sa1 += A_s1[(size_t)h*28 + k];
        if (sa1 != 70) err_audit++;
    }
    CHECK_OR_DIE(err_audit == 0);
    cout << "[" << elapsed() << "s] Exact row-sum audits PASSED across ALL 1,295,600 models (0 errors)!\n";

    // 6. Save k4_n7_tables.bin!
    ofstream out(turan_data_path("k4_n7_tables.bin"), ios::binary);
    auto wi32 = [&](int32_t v) { out.write((char*)&v, 4); };
    wi32(N6); wi32(N7); wi32(NF15);
    out.write((char*)m6.data(), 8LL * N6);
    out.write((char*)m7.data(), 8LL * N7);
    out.write((char*)edge_cnt.data(), N7);
    out.write((char*)del6.data(), 2LL * N7 * 7);
    out.write((char*)A_s1.data(), 1LL * N7 * 28);
    // Aut tables for s=3 (2 types), var4 (4 types), s=5 (23 types)
    for (int tm=0;tm<2;tm++) {
        wi32(nf35[tm]); wi32((int32_t)aut35[tm].size());
        for (auto& perm : aut35[tm]) out.write((char*)perm.data(), 4LL * nf35[tm]);
    }
    for (int tid=0;tid<4;tid++) {
        wi32(nf45[tid]); wi32((int32_t)aut45[tid].size());
        for (auto& perm : aut45[tid]) out.write((char*)perm.data(), 4LL * nf45[tid]);
    }
    for (int tid=0;tid<23;tid++) {
        wi32(nf56[tid]); wi32((int32_t)aut56[tid].size());
        for (auto& perm : aut56[tid]) out.write((char*)perm.data(), 4LL * nf56[tid]);
    }
    out.write((char*)pack_s3.data(), 4LL * N7 * 105);
    out.write((char*)pack_s5.data(), 4LL * N7 * 21);
    out.write((char*)DS4.data(), 2LL * N7 * 7);
    out.write((char*)flatF5.data(), 1LL * N7 * NF15);
    out.write((char*)degF5.data(), 1LL * N7 * NF15);
    out.write((char*)pack_var4.data(), 4LL * N7 * 35);
    out.close();
    cout << "[" << elapsed() << "s] SAVED k4_n7_tables.bin cleanly!\n";
    return 0;
}
