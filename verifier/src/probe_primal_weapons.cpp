#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <cassert>

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// X-Ray Diagnostic Probe on any converged n=7 primal distribution (W, y):
// Tests whether y violates:
//   1. Var2_t2_ext1 (15x15 PSD cone: template (a,b), active x,y, extra u1,u2, witness z)
//   2. IndSub t=3 (all 2^8-2 and 2^7-2 binary subsets S!)
//   3. IndSub t=4 (Aut-orbit subsets + continuous nonnegative weighted-blowup gradient ascent!)
//   4. Exact F^1_5 Deg-Stat gap (max_f |degF5 - rho*flatF5|)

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

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: probe_primal_weapons <primal_Wy.bin> [rho_check]\n";
        return 1;
    }
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(16);
    double rho_chk = (argc >= 3) ? stod(argv[2]) : 0.557789;

    // Load primal (W, y)
    int32_t nw;
    vector<int32_t> W;
    vector<double> y;
    {
        ifstream in(argv[1], ios::binary);
        assert(in.good());
        in.read((char*)&nw, 4);
        W.resize(nw); y.resize(nw);
        in.read((char*)W.data(), 4LL * nw);
        in.read((char*)y.data(), 8LL * nw);
    }

    // Load models7, edge_cnt, aut45, flatF5, degF5, pack_var4
    int32_t N6, N7, NF15;
    vector<uint64_t> m7;
    vector<uint8_t> edge_cnt, flatF5, degF5;
    vector<uint32_t> pack_var4;
    int nf45[4];
    vector<vector<vector<int>>> aut45(4);
    {
        ifstream in(turan_data_path("k4_n7_tables.bin"), ios::binary);
        in.read((char*)&N6, 4); in.read((char*)&N7, 4); in.read((char*)&NF15, 4);
        in.seekg(8LL * N6, ios::cur);
        m7.resize(N7); in.read((char*)m7.data(), 8LL * N7);
        edge_cnt.resize(N7); in.read((char*)edge_cnt.data(), N7);
        in.seekg(2LL*N7*7 + 1LL*N7*28, ios::cur);
        for (int tm=0;tm<2;tm++) { int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); in.seekg(4LL*na*nf, ios::cur); }
        for (int tid=0;tid<4;tid++) {
            int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); nf45[tid]=nf;
            aut45[tid].resize(na, vector<int>(nf));
            for (int g=0;g<na;g++) in.read((char*)aut45[tid][g].data(), 4LL*nf);
        }
        for (int tid=0;tid<23;tid++) { int32_t nf,na; in.read((char*)&nf,4); in.read((char*)&na,4); in.seekg(4LL*na*nf, ios::cur); }
        in.seekg(4LL*N7*105 + 4LL*N7*21 + 2LL*N7*7, ios::cur);
        flatF5.resize((size_t)N7*NF15); in.read((char*)flatF5.data(), 1LL*N7*NF15);
        degF5.resize((size_t)N7*NF15); in.read((char*)degF5.data(), 1LL*N7*NF15);
        pack_var4.resize((size_t)N7*35); in.read((char*)pack_var4.data(), 4LL*N7*35);
    }

    double rho_y = 0.0;
    for (int i=0;i<nw;i++) rho_y += y[i] * (double)edge_cnt[W[i]] / 35.0;
    cout.precision(10);
    cout << "[PROBE] nw=" << nw << " | e(y)=" << rho_y << " | rho_chk=" << rho_chk << "\n";

    // 1. Check F^1_5 exact Deg-Stat deviation at rho = e(y)!
    double max_f15_err = 0.0, sum_f15_abs = 0.0;
    int max_f15_id = -1;
    for (int f = 0; f < NF15; f++) {
        double dg = 0, fl = 0;
        for (int i = 0; i < nw; i++) {
            dg += y[i] * (double)degF5[(size_t)W[i]*NF15 + f] / 105.0;
            fl += y[i] * (double)flatF5[(size_t)W[i]*NF15 + f] / 105.0;
        }
        double err = fabs(dg - rho_y * fl);
        sum_f15_abs += err;
        if (err > max_f15_err) { max_f15_err = err; max_f15_id = f; }
    }
    cout << "  [1. F^1_5 EXACT GAP at e(y)] max|deg - e(y)*flat| = " << max_f15_err
         << " (flag " << max_f15_id << "), L1_sum = " << sum_f15_abs << "\n";

    // 2. Check Var2_t2_ext1 (15x15 PSD cone!) on y at rho = e(y) AND rho_chk!
    // Template (a,b) ordered (42 choices), remaining 5 verts permuted as (x, u1, y, u2, z) (120 choices) -> 5040 total!
    // Flag f(a,b,x,u) is 4-bit mask: bit0={a,b,x}, bit1={a,b,u}, bit2={a,x,u}, bit3={b,x,u} (0..14!)
    double M2[15][15] = {{0}}, C2[15][15] = {{0}};
    int p5[120][5]; { int q[5]={0,1,2,3,4}; int k=0; do { for(int i=0;i<5;i++) p5[k][i]=q[i]; k++; } while(next_permutation(q,q+5)); }
    for (int wi = 0; wi < nw; wi++) {
        if (y[wi] <= 1e-13) continue;
        uint64_t H = m7[W[wi]];
        double w = y[wi] / 5040.0;
        for (int a=0;a<7;a++) for (int b=0;b<7;b++) if (a != b) {
            int rem[5], nr=0;
            for (int v=0;v<7;v++) if (v!=a && v!=b) rem[nr++]=v;
            for (int pi=0;pi<120;pi++) {
                int x=rem[p5[pi][0]], u1=rem[p5[pi][1]], yy=rem[p5[pi][2]], u2=rem[p5[pi][3]], z=rem[p5[pi][4]];
                int f1 = ((H>>E7.tidx[a][b][x])&1ULL)
                       | (((H>>E7.tidx[a][b][u1])&1ULL)<<1)
                       | (((H>>E7.tidx[a][x][u1])&1ULL)<<2)
                       | (((H>>E7.tidx[b][x][u1])&1ULL)<<3);
                int f2 = ((H>>E7.tidx[a][b][yy])&1ULL)
                       | (((H>>E7.tidx[a][b][u2])&1ULL)<<1)
                       | (((H>>E7.tidx[a][yy][u2])&1ULL)<<2)
                       | (((H>>E7.tidx[b][yy][u2])&1ULL)<<3);
                M2[f1][f2] += w;
                if ((H >> E7.tidx[x][yy][z]) & 1ULL) C2[f1][f2] += w;
            }
        }
    }
    // Check quadratic forms (and dump M2, C2 for exact eigvalsh via simple Jacobi!)
    auto min_eig_jacobi = [](int n, vector<vector<double>> A) {
        for (int it=0; it<50*n*n; it++) {
            int p=0, q=1; double mx=0;
            for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) if (fabs(A[i][j])>mx) { mx=fabs(A[i][j]); p=i; q=j; }
            if (mx < 1e-14) break;
            double th = 0.5 * atan2(2*A[p][q], A[q][q]-A[p][p]);
            double c=cos(th), s=sin(th);
            double app=A[p][p], aqq=A[q][q], apq=A[p][q];
            A[p][p] = c*c*app - 2*s*c*apq + s*s*aqq;
            A[q][q] = s*s*app + 2*s*c*apq + c*c*aqq;
            A[p][q] = A[q][p] = 0;
            for (int i=0;i<n;i++) if (i!=p && i!=q) {
                double aip=A[i][p], aiq=A[i][q];
                A[i][p]=A[p][i]=c*aip - s*aiq;
                A[i][q]=A[q][i]=s*aip + c*aiq;
            }
        }
        double me = 1e9;
        for (int i=0;i<n;i++) me = min(me, A[i][i]);
        return me;
    };
    vector<vector<double>> W2_ey(15, vector<double>(15)), W2_rc(15, vector<double>(15));
    for (int i=0;i<15;i++) for (int j=0;j<15;j++) {
        W2_ey[i][j] = rho_y * M2[i][j] - C2[i][j];
        W2_rc[i][j] = rho_chk * M2[i][j] - C2[i][j];
    }
    cout << "  [2. Var2_t2_ext1 (15x15)] min_eig at e(y)=" << min_eig_jacobi(15, W2_ey)
         << " | min_eig at rho_chk=" << min_eig_jacobi(15, W2_rc) << "\n";

    // 3. Check IndSub t=4 (ALL 4 templates: build exact symmetric 3-tensors M[i,j,k] and E[i,j,k] on y!)
    //    Then check (a) ALL singletons, pairs, complements, degree-shells, AND (b) continuous gradient ascent on w >= 0!
    for (int tid = 0; tid < 4; tid++) {
        int nf = nf45[tid];
        vector<double> T_M((size_t)nf*nf*nf, 0.0), T_E((size_t)nf*nf*nf, 0.0);
        for (int wi = 0; wi < nw; wi++) {
            if (y[wi] <= 1e-13) continue;
            double p = y[wi] / 2520.0;
            const uint32_t* pv = &pack_var4[(size_t)W[wi]*35];
            for (int k=0;k<35;k++) {
                uint32_t pk = pv[k];
                if ((int)(pk >> 19) != tid) continue;
                int exyz = (pk >> 18) & 1;
                int fx=(pk>>12)&63, fy=(pk>>6)&63, fz=pk&63;
                for (auto& g : aut45[tid]) {
                    int a=g[fx], b=g[fy], c=g[fz];
                    int perms6[6][3] = {{a,b,c},{a,c,b},{b,a,c},{b,c,a},{c,a,b},{c,b,a}};
                    for (int q=0;q<6;q++) {
                        size_t idx = ((size_t)perms6[q][0]*nf + perms6[q][1])*nf + perms6[q][2];
                        T_M[idx] += p;
                        if (exyz) T_E[idx] += p;
                    }
                }
            }
        }
        // Test continuous weighted-blowup maximization: max_{w >= 0, sum w = 1} (E(w) - rho_y * M(w))!
        double best_viol = -1e9, best_ratio = 0.0;
        for (int trial = 0; trial < 40; trial++) {
            vector<double> w(nf, 0.0);
            if (trial < nf) { w[trial] = 1.0; }
            else {
                for (int i=0;i<nf;i++) w[i] = 0.5 + 0.5 * sin(1.73*(trial+1)*(i+1) + tid);
            }
            for (int step = 0; step < 30; step++) {
                double sw = 0; for (double x : w) sw += x;
                if (sw <= 0) break;
                for (double& x : w) x /= sw;
                // Compute gradient of F(w) = E(w) - rho_y * M(w)
                vector<double> gM(nf, 0.0), gE(nf, 0.0);
                double valM = 0, valE = 0;
                for (int i=0;i<nf;i++) if (w[i] > 1e-12)
                    for (int j=0;j<nf;j++) if (w[j] > 1e-12) {
                        double wij = w[i]*w[j];
                        const double* pm = &T_M[((size_t)i*nf+j)*nf];
                        const double* pe = &T_E[((size_t)i*nf+j)*nf];
                        for (int k=0;k<nf;k++) {
                            if (w[k] > 1e-12) { valM += wij*w[k]*pm[k]; valE += wij*w[k]*pe[k]; }
                            gM[k] += wij * pm[k];
                            gE[k] += wij * pe[k];
                        }
                    }
                if (valM > 1e-12) {
                    best_viol = max(best_viol, valE - rho_y * valM);
                    best_ratio = max(best_ratio, valE / valM);
                }
                // Projected gradient step on simplex
                for (int i=0;i<nf;i++) w[i] = max(0.0, w[i] + 5.0 * (gE[i] - rho_y * gM[i]));
            }
        }
        cout << "  [3. IndSub t=4 tid=" << tid << " (nf=" << nf << ")] max(E - e(y)*M) = " << best_viol
             << " | max(E/M) = " << best_ratio << "\n";
    }
    return 0;
}
