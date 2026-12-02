#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cmath>
#include <cstring>
#include <cstdint>
#include <algorithm>
#include <cassert>

using namespace std;

// Blazing-fast 20-core OpenMP shared library (libk4n7.so) for n=7 K_4^(3)-free flag algebras
// with ALL 32 ordinary PSD blocks + 4 2nd-order Var2_t4 PSD cones + 7 exact DS4 + 63 F^1_5 Deg-Stat!
//
// Block numbering (36 PSD blocks total):
//   0..5   : 6-vertex lifted ordinary blocks (s0_l3[2], s2_l4[11], s4_l5_m0..3[64,56,50,45])
//   6      : s1_l4 [7]
//   7..8   : s3_l5_m0 [236], s3_l5_m1 [191]
//   9..31  : s5_l6_t0..22 [483..1024]
//   32..35 : Var2_t4_m0..3 [64,56,50,45]

struct Ord6Block {
    int nf, denom;
    vector<array<int32_t,4>> ent;
};

struct EngineState {
    bool loaded = false;
    int N6 = 0, N7 = 0, NF15 = 0;
    vector<uint64_t> m6, m7;
    vector<uint8_t> edge_cnt;
    vector<uint16_t> del6;
    vector<uint8_t> A_s1;
    vector<uint32_t> pack_s3;
    vector<uint32_t> pack_s5;
    vector<int16_t> DS4;
    vector<uint8_t> flatF5, degF5;
    vector<uint32_t> pack_var4;

    // 6-vertex ordinary blocks + S_vec (for Jeong baseline reproduction!)
    vector<int32_t> S6_vec; // denom 720
    vector<Ord6Block> ord6;

    // Automorphism tables
    int nf35[2], nf45[4], nf56[23];
    vector<vector<int>> aut35[2];
    vector<vector<int>> aut45[4];
    vector<vector<int>> aut56[23];

    int blk_dim[36];
};

static EngineState G;

extern "C" {

int k4_init(const char* n6_path, const char* n7_path, int nthreads) {
    omp_set_num_threads(nthreads);
    // 1. Load k4_n6_lab.bin
    {
        ifstream in(n6_path, ios::binary);
        if (!in) return -1;
        int32_t N6b; in.read((char*)&N6b, 4);
        in.seekg(8LL * N6b + 4LL * N6b, ios::cur); // skip models6, edge_cnt6
        G.S6_vec.resize(N6b);
        in.read((char*)G.S6_vec.data(), 4LL * N6b);
        int32_t NF14; in.read((char*)&NF14, 4);
        in.seekg(8LL * NF14 * N6b, ios::cur); // skip degF14, flatF14
        int32_t NT6; in.read((char*)&NT6, 4);
        assert(NT6 == 6);
        G.ord6.resize(6);
        for (int b = 0; b < 6; b++) {
            int32_t sl; in.read((char*)&sl, 4); in.seekg(sl, ios::cur);
            int32_t nf, denom, nnz;
            in.read((char*)&nf, 4); in.read((char*)&denom, 4); in.read((char*)&nnz, 4);
            G.ord6[b].nf = nf; G.ord6[b].denom = denom;
            G.ord6[b].ent.resize(nnz);
            in.read((char*)G.ord6[b].ent.data(), 16LL * nnz);
            G.blk_dim[b] = nf;
        }
    }
    // 2. Load k4_n7_tables.bin
    {
        ifstream in(n7_path, ios::binary);
        if (!in) return -2;
        int32_t N6, N7, NF15;
        in.read((char*)&N6, 4); in.read((char*)&N7, 4); in.read((char*)&NF15, 4);
        G.N6 = N6; G.N7 = N7; G.NF15 = NF15;
        G.m6.resize(N6); in.read((char*)G.m6.data(), 8LL * N6);
        G.m7.resize(N7); in.read((char*)G.m7.data(), 8LL * N7);
        G.edge_cnt.resize(N7); in.read((char*)G.edge_cnt.data(), N7);
        G.del6.resize((size_t)N7 * 7); in.read((char*)G.del6.data(), 2LL * N7 * 7);
        G.A_s1.resize((size_t)N7 * 28); in.read((char*)G.A_s1.data(), 1LL * N7 * 28);

        G.blk_dim[6] = 7;
        for (int tm = 0; tm < 2; tm++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            G.nf35[tm] = nf; G.blk_dim[7 + tm] = nf;
            G.aut35[tm].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)G.aut35[tm][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 4; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            G.nf45[tid] = nf; G.blk_dim[32 + tid] = nf;
            G.aut45[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)G.aut45[tid][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 23; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            G.nf56[tid] = nf; G.blk_dim[9 + tid] = nf;
            G.aut56[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)G.aut56[tid][g].data(), 4LL * nf);
        }
        G.pack_s3.resize((size_t)N7 * 105); in.read((char*)G.pack_s3.data(), 4LL * N7 * 105);
        G.pack_s5.resize((size_t)N7 * 21); in.read((char*)G.pack_s5.data(), 4LL * N7 * 21);
        G.DS4.resize((size_t)N7 * 7); in.read((char*)G.DS4.data(), 2LL * N7 * 7);
        G.flatF5.resize((size_t)N7 * NF15); in.read((char*)G.flatF5.data(), 1LL * N7 * NF15);
        G.degF5.resize((size_t)N7 * NF15); in.read((char*)G.degF5.data(), 1LL * N7 * NF15);
        G.pack_var4.resize((size_t)N7 * 35); in.read((char*)G.pack_var4.data(), 4LL * N7 * 35);
    }
    G.loaded = true;
    return 0;
}

void k4_get_meta(int32_t* out_N6, int32_t* out_N7, int32_t* out_NF15, int32_t* out_dims36) {
    *out_N6 = G.N6; *out_N7 = G.N7; *out_NF15 = G.NF15;
    for (int b = 0; b < 36; b++) out_dims36[b] = G.blk_dim[b];
}

void k4_get_edge_density(const int32_t* idx, int n, double* out) {
    for (int i = 0; i < n; i++) out[i] = (double)G.edge_cnt[idx[i]] / 35.0;
}

void k4_get_S_on_W(const int32_t* W, int nw, double* out) {
    for (int wi = 0; wi < nw; wi++) {
        int h = W[wi];
        const uint16_t* d6 = &G.del6[(size_t)h * 7];
        int s = 0;
        for (int k = 0; k < 7; k++) s += G.S6_vec[d6[k]];
        out[wi] = (double)s / (7.0 * 720.0);
    }
}

// Get DS4[wi * 7 + f] / 420.0
void k4_get_DS4_on_W(const int32_t* W, int nw, double* out) {
    for (int wi = 0; wi < nw; wi++) {
        int h = W[wi];
        const int16_t* ds = &G.DS4[(size_t)h * 7];
        for (int f = 0; f < 7; f++) out[wi * 7 + f] = (double)ds[f] / 420.0;
    }
}

// Get degF5 and flatF5 on W (each nw x NF15, already divided by 105.0)
void k4_get_F15_on_W(const int32_t* W, int nw, double* out_deg, double* out_flat) {
    int NF15 = G.NF15;
    for (int wi = 0; wi < nw; wi++) {
        int h = W[wi];
        const uint8_t* dg = &G.degF5[(size_t)h * NF15];
        const uint8_t* fl = &G.flatF5[(size_t)h * NF15];
        for (int f = 0; f < NF15; f++) {
            out_deg[wi * NF15 + f] = (double)dg[f] / 105.0;
            out_flat[wi * NF15 + f] = (double)fl[f] / 105.0;
        }
    }
}

// Helper: symmetrize a d x d matrix Q under auts -> Qhat = sum_g P_g^T Q P_g
// where (P_g^T Q P_g)[i, j] = Q[g[i], g[j]]!
static void symmetrize_Q(int d, const double* Q, const vector<vector<int>>& auts, vector<double>& Qhat) {
    Qhat.assign((size_t)d * d, 0.0);
    for (const auto& g : auts) {
        for (int i = 0; i < d; i++) {
            int gi = g[i];
            const double* Qrow = &Q[(size_t)gi * d];
            double* dst = &Qhat[(size_t)i * d];
            for (int j = 0; j < d; j++) dst[j] += Qrow[g[j]];
        }
    }
}

// Adjoint symmetrize R -> M where M[g[i], g[j]] += R[i, j]!
static void symmetrize_M_adjoint(int d, const vector<double>& R, const vector<vector<int>>& auts, double* M) {
    memset(M, 0, sizeof(double) * (size_t)d * d);
    for (const auto& g : auts) {
        for (int i = 0; i < d; i++) {
            int gi = g[i];
            const double* Rrow = &R[(size_t)i * d];
            double* dst = &M[(size_t)gi * d];
            for (int j = 0; j < d; j++) dst[g[j]] += Rrow[j];
        }
    }
}

// Build moment matrix M_b(y) for ONE block b (0..35) given sparse dual weights (W, y) of length nw!
// For b in 32..35 (Var2_t4), uses rho_var!
void k4_build_M_block(int b, const int32_t* W, const double* y, int nw, double rho_var, double* out_M) {
    int d = G.blk_dim[b];
    if (b >= 0 && b < 6) {
        // 6-vertex lifted block
        vector<double> x6(G.N6, 0.0);
        for (int wi = 0; wi < nw; wi++) {
            double w = y[wi] / 7.0;
            if (w == 0.0) continue;
            const uint16_t* d6 = &G.del6[(size_t)W[wi] * 7];
            for (int k = 0; k < 7; k++) x6[d6[k]] += w;
        }
        memset(out_M, 0, sizeof(double) * (size_t)d * d);
        double inv_d = 1.0 / (double)G.ord6[b].denom;
        for (const auto& e : G.ord6[b].ent) {
            double v = x6[e[0]] * e[3] * inv_d;
            if (v == 0.0) continue;
            if (e[1] == e[2]) out_M[e[1] * d + e[1]] += v;
            else { out_M[e[1] * d + e[2]] += 0.5 * v; out_M[e[2] * d + e[1]] += 0.5 * v; }
        }
    } else if (b == 6) {
        memset(out_M, 0, sizeof(double) * 49);
        for (int wi = 0; wi < nw; wi++) {
            double w = y[wi] / 70.0;
            if (w == 0.0) continue;
            const uint8_t* a1 = &G.A_s1[(size_t)W[wi] * 28];
            for (int j = 0; j < 7; j++) {
                for (int i = 0; i <= j; i++) {
                    double v = w * a1[j*(j+1)/2 + i];
                    if (i == j) out_M[i*7+i] += v;
                    else { out_M[i*7+j] += 0.5*v; out_M[j*7+i] += 0.5*v; }
                }
            }
        }
    } else if (b == 7 || b == 8) {
        int tm = b - 7;
        vector<double> R((size_t)d * d, 0.0);
        for (int wi = 0; wi < nw; wi++) {
            double w = y[wi] / 630.0;
            if (w == 0.0) continue;
            const uint32_t* ps3 = &G.pack_s3[(size_t)W[wi] * 105];
            for (int k = 0; k < 105; k++) {
                uint32_t pk = ps3[k];
                if ((int)(pk >> 16) != tm) continue;
                int f1 = (pk >> 8) & 255, f2 = pk & 255;
                R[(size_t)f1 * d + f2] += 0.5 * w;
                R[(size_t)f2 * d + f1] += 0.5 * w;
            }
        }
        symmetrize_M_adjoint(d, R, G.aut35[tm], out_M);
    } else if (b >= 9 && b < 32) {
        int tid = b - 9;
        vector<double> R((size_t)d * d, 0.0);
        for (int wi = 0; wi < nw; wi++) {
            double w = y[wi] / 2520.0;
            if (w == 0.0) continue;
            const uint32_t* ps5 = &G.pack_s5[(size_t)W[wi] * 21];
            for (int k = 0; k < 21; k++) {
                uint32_t pk = ps5[k];
                if ((int)(pk >> 20) != tid) continue;
                int fx = (pk >> 10) & 1023, fy = pk & 1023;
                R[(size_t)fx * d + fy] += 0.5 * w;
                R[(size_t)fy * d + fx] += 0.5 * w;
            }
        }
        symmetrize_M_adjoint(d, R, G.aut56[tid], out_M);
    } else if (b >= 32 && b < 36) {
        int tid = b - 32;
        vector<double> R((size_t)d * d, 0.0);
        for (int wi = 0; wi < nw; wi++) {
            double yw = y[wi];
            if (yw == 0.0) continue;
            const uint32_t* pv = &G.pack_var4[(size_t)W[wi] * 35];
            for (int k = 0; k < 35; k++) {
                uint32_t pk = pv[k];
                if ((int)(pk >> 19) != tid) continue;
                int exyz = (pk >> 18) & 1;
                double w = yw * (rho_var - (double)exyz) / 2520.0;
                int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                R[(size_t)fx*d+fy] += 0.5*w; R[(size_t)fy*d+fx] += 0.5*w;
                R[(size_t)fx*d+fz] += 0.5*w; R[(size_t)fz*d+fx] += 0.5*w;
                R[(size_t)fy*d+fz] += 0.5*w; R[(size_t)fz*d+fy] += 0.5*w;
            }
        }
        symmetrize_M_adjoint(d, R, G.aut45[tid], out_M);
    }
}

// Build ALL 36 M_b(y) matrices in parallel! out_ptrs[b] points to double[d_b * d_b] (NULL to skip block b)
void k4_build_M_all(const int32_t* W, const double* y, int nw, double rho_var, double** out_ptrs) {
    #pragma omp parallel for schedule(dynamic, 1)
    for (int b = 0; b < 36; b++) {
        if (out_ptrs[b] != nullptr) {
            k4_build_M_block(b, W, y, nw, rho_var, out_ptrs[b]);
        }
    }
}

// Evaluate batch of rank-1 columns v_0..v_{nv-1} (stored row-major nv x d) of block b on subset W (length nw)!
// out_cols[vi * nw + wi] = v_vi^T A_b(W[wi]) v_vi!
// Uses fast symmetrized rank-1 trick: for auts g, (v^T P_g^T A P_g v) = sum_g (v_g[fx] * v_g[fy]) where v_g[i] = v[g[i]]!
// That avoids forming d x d matrices — O(nw * |Aut| * entries)!!
void k4_eval_vecs_on_W(int b, const int32_t* W, int nw, const double* vecs, int nv, double rho_var, double* out_cols) {
    int d = G.blk_dim[b];
    if (b >= 0 && b < 6) {
        // Compute c6[vi * N6 + h6] first, then average over 7 deletions!
        vector<double> c6((size_t)nv * G.N6, 0.0);
        double inv_d = 1.0 / (double)G.ord6[b].denom;
        #pragma omp parallel for schedule(static)
        for (int vi = 0; vi < nv; vi++) {
            const double* v = &vecs[(size_t)vi * d];
            double* dst = &c6[(size_t)vi * G.N6];
            for (const auto& e : G.ord6[b].ent) {
                dst[e[0]] += v[e[1]] * v[e[2]] * e[3] * inv_d;
            }
            double* out = &out_cols[(size_t)vi * nw];
            for (int wi = 0; wi < nw; wi++) {
                const uint16_t* d6 = &G.del6[(size_t)W[wi] * 7];
                double s = 0.0;
                for (int k = 0; k < 7; k++) s += dst[d6[k]];
                out[wi] = s / 7.0;
            }
        }
    } else if (b == 6) {
        #pragma omp parallel for schedule(static)
        for (int vi = 0; vi < nv; vi++) {
            const double* v = &vecs[(size_t)vi * 7];
            double vv[28];
            for (int j = 0; j < 7; j++) for (int i = 0; i <= j; i++) vv[j*(j+1)/2 + i] = v[i] * v[j] / 70.0;
            double* out = &out_cols[(size_t)vi * nw];
            for (int wi = 0; wi < nw; wi++) {
                const uint8_t* a1 = &G.A_s1[(size_t)W[wi] * 28];
                double s = 0.0;
                for (int k = 0; k < 28; k++) s += vv[k] * a1[k];
                out[wi] = s;
            }
        }
    } else if (b == 7 || b == 8) {
        int tm = b - 7;
        const auto& auts = G.aut35[tm];
        int na = (int)auts.size();
        #pragma omp parallel for schedule(static)
        for (int vi = 0; vi < nv; vi++) {
            const double* v = &vecs[(size_t)vi * d];
            vector<double> vg((size_t)na * d);
            for (int g = 0; g < na; g++) for (int i = 0; i < d; i++) vg[(size_t)g * d + i] = v[auts[g][i]];
            double* out = &out_cols[(size_t)vi * nw];
            for (int wi = 0; wi < nw; wi++) {
                const uint32_t* ps3 = &G.pack_s3[(size_t)W[wi] * 105];
                double s = 0.0;
                for (int k = 0; k < 105; k++) {
                    uint32_t pk = ps3[k];
                    if ((int)(pk >> 16) != tm) continue;
                    int f1 = (pk >> 8) & 255, f2 = pk & 255;
                    for (int g = 0; g < na; g++) s += vg[(size_t)g*d + f1] * vg[(size_t)g*d + f2];
                }
                out[wi] = s / 630.0;
            }
        }
    } else if (b >= 9 && b < 32) {
        int tid = b - 9;
        const auto& auts = G.aut56[tid];
        int na = (int)auts.size();
        #pragma omp parallel for schedule(static)
        for (int vi = 0; vi < nv; vi++) {
            const double* v = &vecs[(size_t)vi * d];
            vector<double> vg((size_t)na * d);
            for (int g = 0; g < na; g++) for (int i = 0; i < d; i++) vg[(size_t)g * d + i] = v[auts[g][i]];
            double* out = &out_cols[(size_t)vi * nw];
            for (int wi = 0; wi < nw; wi++) {
                const uint32_t* ps5 = &G.pack_s5[(size_t)W[wi] * 21];
                double s = 0.0;
                for (int k = 0; k < 21; k++) {
                    uint32_t pk = ps5[k];
                    if ((int)(pk >> 20) != tid) continue;
                    int fx = (pk >> 10) & 1023, fy = pk & 1023;
                    for (int g = 0; g < na; g++) s += vg[(size_t)g*d + fx] * vg[(size_t)g*d + fy];
                }
                out[wi] = s / 2520.0;
            }
        }
    } else if (b >= 32 && b < 36) {
        int tid = b - 32;
        const auto& auts = G.aut45[tid];
        int na = (int)auts.size();
        #pragma omp parallel for schedule(static)
        for (int vi = 0; vi < nv; vi++) {
            const double* v = &vecs[(size_t)vi * d];
            vector<double> vg((size_t)na * d);
            for (int g = 0; g < na; g++) for (int i = 0; i < d; i++) vg[(size_t)g * d + i] = v[auts[g][i]];
            double* out = &out_cols[(size_t)vi * nw];
            for (int wi = 0; wi < nw; wi++) {
                const uint32_t* pv = &G.pack_var4[(size_t)W[wi] * 35];
                double s = 0.0;
                for (int k = 0; k < 35; k++) {
                    uint32_t pk = pv[k];
                    if ((int)(pk >> 19) != tid) continue;
                    int exyz = (pk >> 18) & 1;
                    int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                    double qsum = 0.0;
                    for (int g = 0; g < na; g++) {
                        const double* vr = &vg[(size_t)g * d];
                        double a = vr[fx], bb = vr[fy], c = vr[fz];
                        qsum += a*bb + a*c + bb*c;
                    }
                    s += (rho_var - (double)exyz) * qsum;
                }
                out[wi] = s / 2520.0;
            }
        }
    }
}

// BLAZING-FAST FULL SCAN over ALL 1,295,600 n=7 models!
// Given Q_ptrs[36] (each double[d_b * d_b] or NULL if zero),
// tau_S (scalar for S6_vec / 720), tau4[7] (for DS4 / 420),
// w_deg5[NF15] & w_flat5[NF15] (multiplying degF5/105 and flatF5/105),
// rho_var (for Var2 blocks 32..35):
// Computes c_G for ALL N7 models into out_cG[N7] in ~0.08s on 20 Sapphire Rapids cores!!
void k4_eval_all_cG(
    double** Q_ptrs,
    double tau_S,
    const double* tau4,
    const double* w_deg5,
    const double* w_flat5,
    double rho_var,
    double* out_cG
) {
    int N6 = G.N6, N7 = G.N7, NF15 = G.NF15;

    // 1. Precompute c6[0..N6-1] (6-vertex ordinary blocks + tau_S * S6)
    vector<double> c6(N6, 0.0);
    if (tau_S != 0.0) {
        double s_scale = tau_S / 720.0;
        for (int h = 0; h < N6; h++) c6[h] += s_scale * G.S6_vec[h];
    }
    for (int b = 0; b < 6; b++) {
        if (!Q_ptrs[b]) continue;
        const double* Q = Q_ptrs[b];
        int d = G.ord6[b].nf;
        double inv_d = 1.0 / (double)G.ord6[b].denom;
        for (const auto& e : G.ord6[b].ent) {
            c6[e[0]] += Q[e[1] * d + e[2]] * e[3] * inv_d;
        }
    }

    // 2. Precompute Q6_s1[28]
    bool has_s1 = (Q_ptrs[6] != nullptr);
    double Qs1[28] = {0};
    if (has_s1) {
        for (int j = 0; j < 7; j++) for (int i = 0; i <= j; i++)
            Qs1[j*(j+1)/2 + i] = Q_ptrs[6][i * 7 + j] / 70.0;
    }

    // 3. Symmetrize s=3 (2), s=5 (23), Var2_t4 (4) in parallel!
    bool has_s3[2] = {Q_ptrs[7] != nullptr, Q_ptrs[8] != nullptr};
    bool any_s3 = has_s3[0] || has_s3[1];
    vector<double> Qhat_s3[2];

    bool has_s5[23]; bool any_s5 = false;
    vector<double> Qhat_s5[23];
    for (int t = 0; t < 23; t++) { has_s5[t] = (Q_ptrs[9 + t] != nullptr); if (has_s5[t]) any_s5 = true; }

    bool has_v4[4]; bool any_v4 = false;
    vector<double> Qhat_v4[4];
    for (int t = 0; t < 4; t++) { has_v4[t] = (Q_ptrs[32 + t] != nullptr); if (has_v4[t]) any_v4 = true; }

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < 29; idx++) {
        if (idx < 2) {
            if (has_s3[idx]) symmetrize_Q(G.nf35[idx], Q_ptrs[7 + idx], G.aut35[idx], Qhat_s3[idx]);
        } else if (idx < 25) {
            int t = idx - 2;
            if (has_s5[t]) symmetrize_Q(G.nf56[t], Q_ptrs[9 + t], G.aut56[t], Qhat_s5[t]);
        } else {
            int t = idx - 25;
            if (has_v4[t]) symmetrize_Q(G.nf45[t], Q_ptrs[32 + t], G.aut45[t], Qhat_v4[t]);
        }
    }

    // Check active tau4 and F15 weights
    bool any_ds4 = false;
    double t4_sc[7] = {0};
    if (tau4) {
        for (int f = 0; f < 7; f++) { t4_sc[f] = tau4[f] / 420.0; if (t4_sc[f] != 0.0) any_ds4 = true; }
    }
    vector<int> act_f5_deg, act_f5_flat;
    vector<double> wd5_sc(NF15, 0.0), wf5_sc(NF15, 0.0);
    if (w_deg5 && w_flat5) {
        for (int f = 0; f < NF15; f++) {
            wd5_sc[f] = w_deg5[f] / 105.0;
            wf5_sc[f] = w_flat5[f] / 105.0;
            if (wd5_sc[f] != 0.0) act_f5_deg.push_back(f);
            if (wf5_sc[f] != 0.0) act_f5_flat.push_back(f);
        }
    }
    bool any_f5 = !act_f5_deg.empty() || !act_f5_flat.empty();

    // Pointer arrays for zero-overhead inner loop
    const double* p_s3[2] = { has_s3[0] ? Qhat_s3[0].data() : nullptr, has_s3[1] ? Qhat_s3[1].data() : nullptr };
    const double* p_s5[23]; for (int t = 0; t < 23; t++) p_s5[t] = has_s5[t] ? Qhat_s5[t].data() : nullptr;
    const double* p_v4[4];  for (int t = 0; t < 4; t++)  p_v4[t] = has_v4[t] ? Qhat_v4[t].data() : nullptr;

    // 4. Full parallel scan over ALL 1,295,600 models!
    #pragma omp parallel for schedule(static)
    for (int h = 0; h < N7; h++) {
        double val = (double)G.edge_cnt[h] * (1.0 / 35.0);

        // 6-vertex lifted blocks + S
        const uint16_t* d6 = &G.del6[(size_t)h * 7];
        val += (c6[d6[0]] + c6[d6[1]] + c6[d6[2]] + c6[d6[3]] + c6[d6[4]] + c6[d6[5]] + c6[d6[6]]) * (1.0 / 7.0);

        // s=1
        if (has_s1) {
            const uint8_t* a1 = &G.A_s1[(size_t)h * 28];
            double s1 = 0.0;
            for (int k = 0; k < 28; k++) s1 += Qs1[k] * a1[k];
            val += s1;
        }

        // s=3
        if (any_s3) {
            const uint32_t* ps3 = &G.pack_s3[(size_t)h * 105];
            double s3 = 0.0;
            for (int k = 0; k < 105; k++) {
                uint32_t pk = ps3[k];
                int tm = pk >> 16;
                const double* Qm = p_s3[tm];
                if (Qm) {
                    int f1 = (pk >> 8) & 255, f2 = pk & 255;
                    s3 += Qm[f1 * G.nf35[tm] + f2];
                }
            }
            val += s3 * (1.0 / 630.0);
        }

        // s=5
        if (any_s5) {
            const uint32_t* ps5 = &G.pack_s5[(size_t)h * 21];
            double s5 = 0.0;
            for (int k = 0; k < 21; k++) {
                uint32_t pk = ps5[k];
                int tid = pk >> 20;
                const double* Qt = p_s5[tid];
                if (Qt) {
                    int fx = (pk >> 10) & 1023, fy = pk & 1023;
                    s5 += Qt[(size_t)fx * G.nf56[tid] + fy];
                }
            }
            val += s5 * (1.0 / 2520.0);
        }

        // Var2_t4
        if (any_v4) {
            const uint32_t* pv = &G.pack_var4[(size_t)h * 35];
            double sv = 0.0;
            for (int k = 0; k < 35; k++) {
                uint32_t pk = pv[k];
                int tid = pk >> 19;
                const double* Qt = p_v4[tid];
                if (Qt) {
                    int exyz = (pk >> 18) & 1;
                    int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                    int nf = G.nf45[tid];
                    double qsum = Qt[fx*nf + fy] + Qt[fx*nf + fz] + Qt[fy*nf + fz];
                    sv += (rho_var - (double)exyz) * qsum;
                }
            }
            val += sv * (1.0 / 2520.0);
        }

        // DS4
        if (any_ds4) {
            const int16_t* ds = &G.DS4[(size_t)h * 7];
            double sd = 0.0;
            for (int f = 0; f < 7; f++) sd += t4_sc[f] * ds[f];
            val += sd;
        }

        // F15 Deg-Stat
        if (any_f5) {
            const uint8_t* dg = &G.degF5[(size_t)h * NF15];
            const uint8_t* fl = &G.flatF5[(size_t)h * NF15];
            double sf = 0.0;
            for (int f : act_f5_deg)  sf += wd5_sc[f] * dg[f];
            for (int f : act_f5_flat) sf += wf5_sc[f] * fl[f];
            val += sf;
        }

        out_cG[h] = val;
    }
}

} // extern "C"
