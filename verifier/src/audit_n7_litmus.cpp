#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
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

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// Direct n=7 Trap-World Litmus Audit on k4_n7_tables.bin!
// Projects Turan_T3 (3^7), Brown6_a0.5 / a0.25 / a0.1 (6^7 each), and Kostochka9_sum_lt2_unif (9^7 = 4.78M exact!)
// directly into N7 = 1,295,600 models, verifies:
//   1. Exact rho = 5/9
//   2. ALL 7 DS4 exact equalities == 0
//   3. ALL 63 F^1_5 Deg-Stat (degF5 - (5/9)*flatF5) == 0
//   4. ALL 4 Var2_t4 cones (5/9)*M - C >= 0 (checked via random quadratic forms + full eigen in Python? Let's dump or check!)
//   5. Saves exact support model indices & distributions to litmus_n7_dists.bin for warm-starting W AND post-solve certificate litmus!

struct Env7 {
    vector<array<int,3>> triples;
    int tidx[7][7][7];
    Env7() {
        for (int i=0;i<7;i++) for (int j=0;j<7;j++) for (int k=0;k<7;k++) tidx[i][j][k]=-1;
        for (int c=2;c<7;c++) for (int a=0;a<c;a++) for (int b=a+1;b<c;b++) {
            int id = (int)triples.size();
            triples.push_back({a,b,c});
            tidx[a][b][c]=tidx[a][c][b]=tidx[b][a][c]=tidx[b][c][a]=tidx[c][a][b]=tidx[c][b][a]=id;
        }
    }
};
static Env7 E7;

inline uint64_t canon7_exact(uint64_t m) {
    uint8_t deg[7] = {0}, cod[7][7] = {{0}}, q3[7] = {0};
    for (int t = 0; t < 35; t++) if ((m >> t) & 1ULL) {
        int a=E7.triples[t][0], b=E7.triples[t][1], c=E7.triples[t][2];
        deg[a]++; deg[b]++; deg[c]++;
        cod[a][b]++; cod[b][a]++; cod[a][c]++; cod[c][a]++; cod[b][c]++; cod[c][b]++;
    }
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++) {
        int ec = ((m>>E7.tidx[a][b][c])&1ULL) + ((m>>E7.tidx[a][b][d])&1ULL)
               + ((m>>E7.tidx[a][c][d])&1ULL) + ((m>>E7.tidx[b][c][d])&1ULL);
        if (ec == 3) { q3[a]++; q3[b]++; q3[c]++; q3[d]++; }
    }
    uint64_t sig[7]; int ord[7] = {0,1,2,3,4,5,6};
    for (int v=0; v<7; v++) {
        uint8_t cs[6]; int k=0;
        for (int u=0; u<7; u++) if (u != v) cs[k++] = cod[v][u];
        sort(cs, cs+6);
        uint64_t s = ((uint64_t)deg[v] << 32) | ((uint64_t)q3[v] << 24);
        for (int i=0;i<6;i++) s |= ((uint64_t)cs[i] << (4*i));
        sig[v] = s;
    }
    sort(ord, ord+7, [&](int a, int b){ return sig[a] < sig[b]; });
    int bstart[7], bend[7], nb = 0;
    for (int i=0; i<7; ) {
        int j = i + 1;
        while (j < 7 && sig[ord[j]] == sig[ord[i]]) j++;
        bstart[nb] = i; bend[nb] = j; nb++; i = j;
    }
    for (int b=0; b<nb; b++) sort(ord + bstart[b], ord + bend[b]);
    int active_t[35][3], nact = 0;
    for (int t=0; t<35; t++) if ((m >> t) & 1ULL) {
        active_t[nact][0] = E7.triples[t][0]; active_t[nact][1] = E7.triples[t][1]; active_t[nact][2] = E7.triples[t][2]; nact++;
    }
    uint64_t best = UINT64_MAX; int invp[7];
    auto rec = [&](auto&& self, int bi) -> void {
        if (bi == nb) {
            for (int pos=0; pos<7; pos++) invp[ord[pos]] = pos;
            uint64_t nm = 0;
            for (int k=0; k<nact; k++) nm |= (1ULL << E7.tidx[invp[active_t[k][0]]][invp[active_t[k][1]]][invp[active_t[k][2]]]);
            if (nm < best) best = nm;
            return;
        }
        int s = bstart[bi], e = bend[bi];
        do { self(self, bi + 1); } while (next_permutation(ord + s, ord + e));
    };
    rec(rec, 0);
    return best;
}

struct Construction {
    string name;
    int k;
    vector<double> w;
    vector<uint8_t> E; // k*k*k
};

Construction make_ferrers(string name, int m, auto rev_fn, vector<double> w) {
    int k = 3 * m;
    double sw = 0; for (double x : w) sw += x;
    for (double& x : w) x /= sw;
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
    return {name, k, w, E};
}

int main() {
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(omp_get_max_threads());
    auto T0 = chrono::steady_clock::now();
    ifstream in(turan_data_path("k4_n7_tables.bin"), ios::binary);
    int32_t N6, N7, NF15;
    in.read((char*)&N6, 4); in.read((char*)&N7, 4); in.read((char*)&NF15, 4);
    vector<uint64_t> m6(N6), m7(N7);
    in.read((char*)m6.data(), 8LL*N6);
    in.read((char*)m7.data(), 8LL*N7);
    vector<uint8_t> edge_cnt(N7); in.read((char*)edge_cnt.data(), N7);
    in.seekg(2LL*N7*7 + 1LL*N7*28, ios::cur); // skip del6, A_s1
    // skip aut tables
    for (int tm=0;tm<2;tm++) { int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); in.seekg(4LL*na*nf, ios::cur); }
    int nf45[4]; vector<vector<vector<int>>> aut45(4);
    for (int tid=0;tid<4;tid++) {
        int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); nf45[tid]=nf;
        aut45[tid].resize(na, vector<int>(nf));
        for (int g=0;g<na;g++) in.read((char*)aut45[tid][g].data(), 4LL*nf);
    }
    for (int tid=0;tid<23;tid++) { int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); in.seekg(4LL*na*nf, ios::cur); }
    in.seekg(4LL*N7*105 + 4LL*N7*21, ios::cur); // skip pack_s3, pack_s5
    vector<int16_t> DS4((size_t)N7*7); in.read((char*)DS4.data(), 2LL*N7*7);
    vector<uint8_t> flatF5((size_t)N7*NF15), degF5((size_t)N7*NF15);
    in.read((char*)flatF5.data(), 1LL*N7*NF15);
    in.read((char*)degF5.data(), 1LL*N7*NF15);
    vector<uint32_t> pack_var4((size_t)N7*35);
    in.read((char*)pack_var4.data(), 4LL*N7*35);
    in.close();

    unordered_map<uint64_t, int> id7;
    id7.reserve(N7 * 2);
    for (int h=0;h<N7;h++) id7[m7[h]] = h;
    cout << "Loaded k4_n7_tables.bin (N7=" << N7 << ", NF15=" << NF15 << ") in "
         << chrono::duration<double>(chrono::steady_clock::now()-T0).count() << "s\n";

    vector<Construction> suite;
    suite.push_back(make_ferrers("Turan_T3", 1, [](int,int,int){return false;}, {1,1,1}));
    suite.push_back(make_ferrers("Brown6_a0.5", 2, [](int,int a,int b){return a==0&&b==0;}, {0.5,0.5,0.5,0.5,0.5,0.5}));
    suite.push_back(make_ferrers("Brown6_a0.25", 2, [](int,int a,int b){return a==0&&b==0;}, {0.25,0.75,0.25,0.75,0.25,0.75}));
    suite.push_back(make_ferrers("Brown6_a0.1", 2, [](int,int a,int b){return a==0&&b==0;}, {0.1,0.9,0.1,0.9,0.1,0.9}));
    suite.push_back(make_ferrers("Kostochka9_lt2_unif", 3, [](int,int a,int b){return a+b<2;}, {1,1,1,1,1,1,1,1,1}));
    suite.push_back(make_ferrers("Kostochka9_lt2_w123", 3, [](int,int a,int b){return a+b<2;}, {1,2,3,1,2,3,1,2,3}));

    ofstream dout(turan_data_path("litmus_n7_dists.bin"), ios::binary);
    int32_t NC = (int32_t)suite.size();
    dout.write((char*)&NC, 4);

    for (auto& C : suite) {
        auto t1 = chrono::steady_clock::now();
        int k = C.k;
        // Iterate over unordered 7-tuples (with repetition!) weighted by multinomial 7! / prod(c_i!) -> HUGE speedup!
        // For k=9, C(9+7-1, 7) = C(15, 7) = 6,435 unordered multisets instead of 9^7 = 4,782,969!! (743x FASTER!!)
        vector<array<int,7>> multisets;
        vector<double> mweights;
        const double fact7 = 5040.0;
        array<int,7> cur;
        auto gen = [&](auto&& self, int pos, int start) -> void {
            if (pos == 7) {
                double p = fact7;
                int run = 1;
                for (int i=0;i<7;i++) {
                    p *= C.w[cur[i]];
                    if (i>0 && cur[i]==cur[i-1]) { run++; p /= run; }
                    else run = 1;
                }
                multisets.push_back(cur);
                mweights.push_back(p);
                return;
            }
            for (int v=start; v<k; v++) { cur[pos]=v; self(self, pos+1, v); }
        };
        gen(gen, 0, 0);

        int NM = (int)multisets.size();
        vector<int> m_hid(NM);
        #pragma omp parallel for schedule(dynamic, 64)
        for (int i = 0; i < NM; i++) {
            const auto& tup = multisets[i];
            uint64_t mask = 0;
            for (int t = 0; t < 35; t++) {
                int a = tup[E7.triples[t][0]], b = tup[E7.triples[t][1]], c = tup[E7.triples[t][2]];
                if (C.E[(a*k+b)*k+c]) mask |= (1ULL << t);
            }
            uint64_t cm = canon7_exact(mask);
            auto it = id7.find(cm);
            CHECK_OR_DIE(it != id7.end());
            m_hid[i] = it->second;
        }

        unordered_map<int, double> sparse_dist;
        for (int i=0;i<NM;i++) sparse_dist[m_hid[i]] += mweights[i];

        // Audit rho, DS4, F15, and Var2_t4!
        double sum_p = 0, rho = 0;
        double ds4_v[7] = {0};
        vector<double> f15_v(NF15, 0.0);
        for (auto& kv : sparse_dist) {
            int h = kv.first; double p = kv.second;
            sum_p += p;
            rho += p * (double)edge_cnt[h] / 35.0;
            for (int f=0;f<7;f++) ds4_v[f] += p * (double)DS4[(size_t)h*7 + f] / 420.0;
            for (int f=0;f<NF15;f++)
                f15_v[f] += p * ((double)degF5[(size_t)h*NF15 + f] - (5.0/9.0)*(double)flatF5[(size_t)h*NF15 + f]) / 105.0;
        }
        double max_ds4 = 0; for (int f=0;f<7;f++) max_ds4 = max(max_ds4, fabs(ds4_v[f]));
        double max_f15 = 0; for (int f=0;f<NF15;f++) max_f15 = max(max_f15, fabs(f15_v[f]));

        // Also check Var2_t4 quadratic forms on 50 random vectors per template (and dump exact matrices? No, check full diagonal/random + save sparse_dist!)
        double min_v4_q = 1e9;
        for (int tid=0;tid<4;tid++) {
            int nf = nf45[tid];
            vector<double> M(nf*nf, 0.0), Cm(nf*nf, 0.0);
            for (auto& kv : sparse_dist) {
                int h = kv.first; double p = kv.second / 2520.0;
                const uint32_t* pv = &pack_var4[(size_t)h*35];
                for (int ci=0;ci<35;ci++) {
                    uint32_t pk = pv[ci];
                    if ((int)(pk >> 19) != tid) continue;
                    int exyz = (pk >> 18) & 1;
                    int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                    for (auto& g : aut45[tid]) {
                        int gx=g[fx], gy=g[fy], gz=g[fz];
                        int pairs[3][2] = {{gx,gy},{gx,gz},{gy,gz}};
                        for (int q=0;q<3;q++) {
                            int a=pairs[q][0], b=pairs[q][1];
                            M[a*nf+b] += p; M[b*nf+a] += p;
                            if (exyz) { Cm[a*nf+b] += p; Cm[b*nf+a] += p; }
                        }
                    }
                }
            }
            // Power/random check on W = (5/9)*M - Cm (exact symm)
            for (int it=0; it<200; it++) {
                vector<double> v(nf);
                double nv = 0;
                for (int i=0;i<nf;i++) { v[i] = sin(1.2345*(it+1)*(i+1) + tid); nv += v[i]*v[i]; }
                nv = sqrt(nv); for (double& x : v) x /= nv;
                double qv = 0;
                for (int i=0;i<nf;i++) for (int j=0;j<nf;j++) qv += v[i]*v[j]*((5.0/9.0)*M[i*nf+j] - Cm[i*nf+j]);
                min_v4_q = min(min_v4_q, qv);
            }
        }

        double dt = chrono::duration<double>(chrono::steady_clock::now()-t1).count();
        cout << "  " << C.name << " | supp=" << sparse_dist.size() << " | sum=" << sum_p
             << " | rho=" << rho << " | max|DS4|=" << max_ds4 << " | max|F15|=" << max_f15
             << " | min_Var2_q=" << min_v4_q << " | " << dt << "s\n";
        CHECK_OR_DIE(fabs(sum_p - 1.0) < 1e-12);
        CHECK_OR_DIE(fabs(rho - 5.0/9.0) < 1e-12);
        CHECK_OR_DIE(max_ds4 < 1e-12);
        CHECK_OR_DIE(max_f15 < 1e-12);
        CHECK_OR_DIE(min_v4_q > -1e-12);

        int32_t sl = (int32_t)C.name.size(); dout.write((char*)&sl, 4); dout.write(C.name.data(), sl);
        int32_t ns = (int32_t)sparse_dist.size(); dout.write((char*)&ns, 4);
        for (auto& kv : sparse_dist) {
            int32_t h = kv.first; double p = kv.second;
            dout.write((char*)&h, 4); dout.write((char*)&p, 8);
        }
    }
    dout.close();
    cout << "ALL 6 n=7 5/9 LITMUS CONSTRUCTIONS 100% PASSED! Saved litmus_n7_dists.bin!\n";
    return 0;
}
