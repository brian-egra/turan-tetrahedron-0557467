#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cmath>
#include <cstring>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <chrono>

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// Blazing-fast 20-core SDPA-sparse (.dat-s) writer for SUBSPACE-SDP-CG on n=7 K_4^(3)-free!
// Projects ALL 36 PSD blocks (32 ordinary + 4 Var2_t4) into adaptive subspaces U_b (d_b x r_b),
// writes exact CSDP .dat-s in ~1-2 seconds!
//
// Input binary format (subspace_in.bin):
//   int32_t nw, use_S, use_ds4, use_f15, use_zhi
//   double  rho_lo, rho_hi
//   int32_t W[nw]
//   for b = 0..35:
//     int32_t rb, db
//     double  U_b[db * rb]  (row-major: flag i, basis vector p)

struct Ord6Block {
    int nf, denom;
    vector<array<int32_t,4>> ent;
};

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: write_subspace_sdp <subspace_in.bin> <out.dat-s> <out_meta.txt> [trace_reg]\n";
        return 1;
    }
    double trace_reg = (argc >= 5) ? stod(argv[4]) : 0.0;
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(omp_get_max_threads());
    auto T0 = chrono::steady_clock::now();

    // 1. Load subspace_in.bin
    int32_t nw, use_S, use_ds4, use_f15, use_zhi;
    double rho_lo, rho_hi;
    vector<int32_t> W;
    int32_t rb[36], db_in[36];
    vector<vector<double>> U(36);
    int32_t n_rank1 = 0;
    vector<int32_t> r1_blk;             // length n_rank1: block b of rank-1 vec k
    vector<int32_t> r1_gid[36];         // global index 0..n_rank1-1 of each vec in block b
    vector<vector<double>> V1(36);      // row-major [db * n1[b]]: flag i, vec local_k
    int32_t n1[36] = {0};
    {
        ifstream in(argv[1], ios::binary);
        assert(in.good());
        in.read((char*)&nw, 4);
        in.read((char*)&use_S, 4); in.read((char*)&use_ds4, 4);
        in.read((char*)&use_f15, 4); in.read((char*)&use_zhi, 4);
        in.read((char*)&rho_lo, 8); in.read((char*)&rho_hi, 8);
        W.resize(nw); in.read((char*)W.data(), 4LL * nw);
        for (int b = 0; b < 36; b++) {
            in.read((char*)&rb[b], 4); in.read((char*)&db_in[b], 4);
            if (rb[b] > 0) {
                U[b].resize((size_t)db_in[b] * rb[b]);
                in.read((char*)U[b].data(), 8LL * db_in[b] * rb[b]);
            }
        }
        // Optional full-spectrum rank-1 eigenvector bank (for diagonal block c_k >= 0!)
        int32_t nr1_tmp = 0;
        if (in.read((char*)&nr1_tmp, 4) && nr1_tmp > 0) {
            n_rank1 = nr1_tmp;
            r1_blk.resize(n_rank1);
            vector<vector<vector<double>>> tmp_v(36);
            for (int k = 0; k < n_rank1; k++) {
                int32_t bk, dk;
                in.read((char*)&bk, 4); in.read((char*)&dk, 4);
                assert(bk >= 0 && bk < 36 && dk == db_in[bk]);
                r1_blk[k] = bk;
                r1_gid[bk].push_back(k);
                vector<double> vec(dk);
                in.read((char*)vec.data(), 8LL * dk);
                tmp_v[bk].push_back(move(vec));
            }
            for (int b = 0; b < 36; b++) {
                n1[b] = (int32_t)tmp_v[b].size();
                if (n1[b] > 0) {
                    int d = db_in[b], m = n1[b];
                    V1[b].resize((size_t)d * m);
                    for (int k = 0; k < m; k++)
                        for (int i = 0; i < d; i++)
                            V1[b][(size_t)i * m + k] = tmp_v[b][k][i];
                }
            }
        }
    }

    // 2. Load n=6 and n=7 tables
    int32_t N6, N7, NF15;
    vector<int32_t> S6_vec;
    vector<Ord6Block> ord6(6);
    {
        ifstream in(turan_data_path("k4_n6_lab.bin"), ios::binary);
        int32_t N6b; in.read((char*)&N6b, 4);
        in.seekg(8LL * N6b + 4LL * N6b, ios::cur);
        S6_vec.resize(N6b); in.read((char*)S6_vec.data(), 4LL * N6b);
        int32_t NF14; in.read((char*)&NF14, 4);
        in.seekg(8LL * NF14 * N6b, ios::cur);
        int32_t NT6; in.read((char*)&NT6, 4); assert(NT6 == 6);
        for (int b = 0; b < 6; b++) {
            int32_t sl; in.read((char*)&sl, 4); in.seekg(sl, ios::cur);
            int32_t nf, denom, nnz;
            in.read((char*)&nf, 4); in.read((char*)&denom, 4); in.read((char*)&nnz, 4);
            ord6[b].nf = nf; ord6[b].denom = denom;
            ord6[b].ent.resize(nnz);
            in.read((char*)ord6[b].ent.data(), 16LL * nnz);
        }
    }

    vector<uint8_t> edge_cnt, A_s1, flatF5, degF5;
    vector<uint16_t> del6;
    vector<uint32_t> pack_s3, pack_s5, pack_var4;
    vector<int16_t> DS4;
    int nf35[2], nf45[4], nf56[23];
    vector<vector<int>> aut35[2], aut45[4], aut56[23];
    {
        ifstream in(turan_data_path("k4_n7_tables.bin"), ios::binary);
        in.read((char*)&N6, 4); in.read((char*)&N7, 4); in.read((char*)&NF15, 4);
        in.seekg(8LL * N6 + 8LL * N7, ios::cur);
        edge_cnt.resize(N7); in.read((char*)edge_cnt.data(), N7);
        del6.resize((size_t)N7 * 7); in.read((char*)del6.data(), 2LL * N7 * 7);
        A_s1.resize((size_t)N7 * 28); in.read((char*)A_s1.data(), 1LL * N7 * 28);
        for (int tm = 0; tm < 2; tm++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf35[tm] = nf; aut35[tm].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut35[tm][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 4; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf45[tid] = nf; aut45[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut45[tid][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 23; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf56[tid] = nf; aut56[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut56[tid][g].data(), 4LL * nf);
        }
        pack_s3.resize((size_t)N7 * 105); in.read((char*)pack_s3.data(), 4LL * N7 * 105);
        pack_s5.resize((size_t)N7 * 21); in.read((char*)pack_s5.data(), 4LL * N7 * 21);
        DS4.resize((size_t)N7 * 7); in.read((char*)DS4.data(), 2LL * N7 * 7);
        flatF5.resize((size_t)N7 * NF15); in.read((char*)flatF5.data(), 1LL * N7 * NF15);
        degF5.resize((size_t)N7 * NF15); in.read((char*)degF5.data(), 1LL * N7 * NF15);
        pack_var4.resize((size_t)N7 * 35); in.read((char*)pack_var4.data(), 4LL * N7 * 35);
    }

    // Active PSD blocks map: csdp_blk_id (1..n_psd) -> orig block b (0..35)
    vector<int> act_blks;
    int blk_to_csdp[36]; fill(blk_to_csdp, blk_to_csdp + 36, -1);
    for (int b = 0; b < 36; b++) {
        if (rb[b] > 0) {
            blk_to_csdp[b] = (int)act_blks.size() + 1;
            act_blks.push_back(b);
        }
    }
    int n_psd = (int)act_blks.size();
    int nblocks = n_psd + 1; // last block is diagonal

    // Diagonal block layout (1-indexed):
    //   1             : alpha (= B)
    //   2 .. 1+nw     : slacks s_0..s_{nw-1}
    //   optional S    : S_pos, S_neg, box_s_pos, box_s_neg (4) -> 2 box constraints!
    //   optional DS4  : tau4_pos[0..5], tau4_neg[0..5], box_slacks[0..11] (24) -> 12 box constraints!
    //   optional F15  : z_lo[0..NF15-1] (63), optional z_hi[0..NF15-1] (63)
    int cur_d = 2 + nw;
    int idx_S = -1, idx_ds4 = -1, idx_f15_lo = -1, idx_f15_hi = -1, idx_r1 = -1;
    int n_box = 0;
    if (use_S) { idx_S = cur_d; cur_d += 4; n_box += 2; }
    if (use_ds4) { idx_ds4 = cur_d; cur_d += 24; n_box += 12; }
    if (use_f15) {
        idx_f15_lo = cur_d; cur_d += NF15;
        if (use_zhi) { idx_f15_hi = cur_d; cur_d += NF15; }
    }
    if (n_rank1 > 0) { idx_r1 = cur_d; cur_d += n_rank1; }
    int diag_sz = cur_d - 1;
    int m_tot = nw + n_box;

    // Save metadata
    {
        ofstream mf(argv[3]);
        mf << "nw " << nw << "\n";
        mf << "n_psd " << n_psd << "\n";
        mf << "nblocks " << nblocks << "\n";
        mf << "diag_sz " << diag_sz << "\n";
        mf << "idx_S " << idx_S << "\n";
        mf << "idx_ds4 " << idx_ds4 << "\n";
        mf << "idx_f15_lo " << idx_f15_lo << "\n";
        mf << "idx_f15_hi " << idx_f15_hi << "\n";
        mf << "idx_r1 " << idx_r1 << "\n";
        mf << "n_rank1 " << n_rank1 << "\n";
        mf << "NF15 " << NF15 << "\n";
        for (int k = 0; k < n_psd; k++) {
            int b = act_blks[k];
            mf << "blk " << (k + 1) << " " << b << " " << rb[b] << "\n";
        }
    }

    // Precompute 6-vertex projected tensors T6[b][h6][p*r + q] for active b in 0..5 (and T6_r1 for rank-1!)
    vector<vector<double>> T6[6], T6_r1[6];
    for (int b = 0; b < 6; b++) {
        double inv_d = 1.0 / (double)ord6[b].denom;
        if (rb[b] > 0) {
            int r = rb[b];
            T6[b].assign(N6, vector<double>(r * r, 0.0));
            for (const auto& e : ord6[b].ent) {
                int h6 = e[0], i = e[1], j = e[2];
                double c = e[3] * inv_d;
                const double* ui = &U[b][(size_t)i * r];
                const double* uj = &U[b][(size_t)j * r];
                double* dst = T6[b][h6].data();
                if (i == j) {
                    for (int p = 0; p < r; p++) {
                        double uip = c * ui[p];
                        for (int q = p; q < r; q++) dst[p * r + q] += uip * ui[q];
                    }
                } else {
                    double hc = 0.5 * c;
                    for (int p = 0; p < r; p++) {
                        double uip = hc * ui[p], ujp = hc * uj[p];
                        for (int q = p; q < r; q++) dst[p * r + q] += uip * uj[q] + ujp * ui[q];
                    }
                }
            }
        }
        if (n1[b] > 0) {
            int m = n1[b];
            T6_r1[b].assign(N6, vector<double>(m, 0.0));
            for (const auto& e : ord6[b].ent) {
                int h6 = e[0], i = e[1], j = e[2];
                double c = e[3] * inv_d;
                const double* vi = &V1[b][(size_t)i * m];
                const double* vj = &V1[b][(size_t)j * m];
                double* dst = T6_r1[b][h6].data();
                for (int k = 0; k < m; k++) dst[k] += c * vi[k] * vj[k];
            }
        }
    }

    // Precompute automorphism-permuted bases Ug and Vg_r1
    auto build_Ug = [](int d, int r, const vector<double>& Ub, const vector<vector<int>>& auts) {
        int na = (int)auts.size();
        vector<vector<double>> Ug(na, vector<double>((size_t)d * r));
        for (int g = 0; g < na; g++) {
            for (int i = 0; i < d; i++) {
                memcpy(&Ug[g][(size_t)i * r], &Ub[(size_t)auts[g][i] * r], sizeof(double) * r);
            }
        }
        return Ug;
    };
    vector<vector<double>> Ug_s3[2], Ug_s5[23], Ug_v4[4];
    vector<vector<double>> Vg_s3[2], Vg_s5[23], Vg_v4[4];
    for (int tm = 0; tm < 2; tm++) {
        if (rb[7 + tm] > 0) Ug_s3[tm] = build_Ug(nf35[tm], rb[7 + tm], U[7 + tm], aut35[tm]);
        if (n1[7 + tm] > 0) Vg_s3[tm] = build_Ug(nf35[tm], n1[7 + tm], V1[7 + tm], aut35[tm]);
    }
    for (int tid = 0; tid < 23; tid++) {
        if (rb[9 + tid] > 0) Ug_s5[tid] = build_Ug(nf56[tid], rb[9 + tid], U[9 + tid], aut56[tid]);
        if (n1[9 + tid] > 0) Vg_s5[tid] = build_Ug(nf56[tid], n1[9 + tid], V1[9 + tid], aut56[tid]);
    }
    for (int tid = 0; tid < 4; tid++) {
        if (rb[32 + tid] > 0) Ug_v4[tid] = build_Ug(nf45[tid], rb[32 + tid], U[32 + tid], aut45[tid]);
        if (n1[32 + tid] > 0) Vg_v4[tid] = build_Ug(nf45[tid], n1[32 + tid], V1[32 + tid], aut45[tid]);
    }

    // Project ALL nw models in parallel into string buffers (one per wi) so file write is blazing fast & strictly ordered!
    vector<string> line_bufs(nw);
    #pragma omp parallel for schedule(dynamic, 16)
    for (int wi = 0; wi < nw; wi++) {
        int h = W[wi];
        int m_idx = wi + 1;
        string s;
        s.reserve(16384);
        char tmp[128];
        auto emit = [&](int blk, int i1, int j1, double val) {
            if (fabs(val) <= 1e-13) return;
            int n = snprintf(tmp, sizeof(tmp), "%d %d %d %d %.15g\n", m_idx, blk, i1, j1, val);
            s.append(tmp, n);
        };

        // (a) 6-vertex blocks (0..5)
        const uint16_t* d6 = &del6[(size_t)h * 7];
        for (int b = 0; b < 6; b++) {
            int r = rb[b]; if (r == 0) continue;
            int cblk = blk_to_csdp[b];
            for (int p = 0; p < r; p++) {
                for (int q = p; q < r; q++) {
                    double acc = 0.0;
                    int idx = p * r + q;
                    for (int k = 0; k < 7; k++) acc += T6[b][d6[k]][idx];
                    emit(cblk, p + 1, q + 1, -acc / 7.0);
                }
            }
        }

        // (b) s=1 (b=6)
        if (rb[6] > 0) {
            int r = rb[6], cblk = blk_to_csdp[6];
            vector<double> M(r * r, 0.0);
            const uint8_t* a1 = &A_s1[(size_t)h * 28];
            for (int j = 0; j < 7; j++) {
                for (int i = 0; i <= j; i++) {
                    int cnt = a1[j * (j + 1) / 2 + i];
                    if (!cnt) continue;
                    const double* ui = &U[6][(size_t)i * r];
                    const double* uj = &U[6][(size_t)j * r];
                    if (i == j) {
                        double c = (double)cnt / 70.0;
                        for (int p = 0; p < r; p++) for (int q = p; q < r; q++) M[p*r+q] += c * ui[p] * ui[q];
                    } else {
                        double c = 0.5 * (double)cnt / 70.0;
                        for (int p = 0; p < r; p++) for (int q = p; q < r; q++) M[p*r+q] += c * (ui[p]*uj[q] + uj[p]*ui[q]);
                    }
                }
            }
            for (int p = 0; p < r; p++) for (int q = p; q < r; q++) emit(cblk, p + 1, q + 1, -M[p*r+q]);
        }

        // (c) s=3 (b=7,8)
        for (int tm = 0; tm < 2; tm++) {
            int b = 7 + tm; int r = rb[b]; if (r == 0) continue;
            int cblk = blk_to_csdp[b];
            vector<double> M(r * r, 0.0);
            const uint32_t* ps3 = &pack_s3[(size_t)h * 105];
            int na = (int)Ug_s3[tm].size();
            const double inv = 0.5 / 630.0;
            for (int k = 0; k < 105; k++) {
                uint32_t pk = ps3[k]; if ((int)(pk >> 16) != tm) continue;
                int f1 = (pk >> 8) & 255, f2 = pk & 255;
                for (int g = 0; g < na; g++) {
                    const double* u1 = &Ug_s3[tm][g][(size_t)f1 * r];
                    const double* u2 = &Ug_s3[tm][g][(size_t)f2 * r];
                    for (int p = 0; p < r; p++) {
                        double a1 = u1[p], a2 = u2[p];
                        double* Mp = &M[p * r];
                        for (int q = p; q < r; q++) Mp[q] += a1 * u2[q] + a2 * u1[q];
                    }
                }
            }
            for (int p = 0; p < r; p++) for (int q = p; q < r; q++) emit(cblk, p + 1, q + 1, -M[p*r+q] * inv);
        }

        // (d) s=5 (b=9..31): ONLY touch types that actually appear in h!
        {
            const uint32_t* ps5 = &pack_s5[(size_t)h * 21];
            uint32_t present_mask = 0;
            for (int k = 0; k < 21; k++) {
                int tid = ps5[k] >> 20;
                if (rb[9 + tid] > 0) present_mask |= (1U << tid);
            }
            const double inv = 0.5 / 2520.0;
            for (int tid = 0; tid < 23; tid++) {
                if (!((present_mask >> tid) & 1U)) continue;
                int b = 9 + tid; int r = rb[b]; int cblk = blk_to_csdp[b];
                vector<double> M(r * r, 0.0);
                int na = (int)Ug_s5[tid].size();
                for (int k = 0; k < 21; k++) {
                    uint32_t pk = ps5[k]; if ((int)(pk >> 20) != tid) continue;
                    int fx = (pk >> 10) & 1023, fy = pk & 1023;
                    for (int g = 0; g < na; g++) {
                        const double* u1 = &Ug_s5[tid][g][(size_t)fx * r];
                        const double* u2 = &Ug_s5[tid][g][(size_t)fy * r];
                        for (int p = 0; p < r; p++) {
                            double a1 = u1[p], a2 = u2[p];
                            double* Mp = &M[p * r];
                            for (int q = p; q < r; q++) Mp[q] += a1 * u2[q] + a2 * u1[q];
                        }
                    }
                }
                for (int p = 0; p < r; p++) for (int q = p; q < r; q++) emit(cblk, p + 1, q + 1, -M[p*r+q] * inv);
            }
        }

        // (e) Var2_t4 (b=32..35)
        {
            const uint32_t* pv = &pack_var4[(size_t)h * 35];
            uint32_t present_mask = 0;
            for (int k = 0; k < 35; k++) {
                int tid = pv[k] >> 19;
                if (rb[32 + tid] > 0) present_mask |= (1U << tid);
            }
            const double inv = 0.5 / 2520.0;
            for (int tid = 0; tid < 4; tid++) {
                if (!((present_mask >> tid) & 1U)) continue;
                int b = 32 + tid; int r = rb[b]; int cblk = blk_to_csdp[b];
                vector<double> M(r * r, 0.0);
                int na = (int)Ug_v4[tid].size();
                for (int k = 0; k < 35; k++) {
                    uint32_t pk = pv[k]; if ((int)(pk >> 19) != tid) continue;
                    int exyz = (pk >> 18) & 1;
                    double w = (rho_hi - (double)exyz) * inv;
                    int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                    for (int g = 0; g < na; g++) {
                        const double* ua = &Ug_v4[tid][g][(size_t)fx * r];
                        const double* ub = &Ug_v4[tid][g][(size_t)fy * r];
                        const double* uc = &Ug_v4[tid][g][(size_t)fz * r];
                        for (int p = 0; p < r; p++) {
                            double ap = ua[p], bp = ub[p], cp = uc[p];
                            double* Mp = &M[p * r];
                            for (int q = p; q < r; q++) {
                                double aq = ua[q], bq = ub[q], cq = uc[q];
                                Mp[q] += w * (ap*bq + bp*aq + ap*cq + cp*aq + bp*cq + cp*bq);
                            }
                        }
                    }
                }
                for (int p = 0; p < r; p++) for (int q = p; q < r; q++) emit(cblk, p + 1, q + 1, -M[p*r+q]);
            }
        }

        // (f) Diagonal block (strictly increasing index order!)
        emit(nblocks, 1, 1, 1.0);
        emit(nblocks, 2 + wi, 2 + wi, -1.0);
        if (use_S) {
            int ss = 0; for (int k = 0; k < 7; k++) ss += S6_vec[d6[k]];
            double sv = (double)ss / (7.0 * 720.0);
            emit(nblocks, idx_S, idx_S, -sv);
            emit(nblocks, idx_S + 1, idx_S + 1, sv);
        }
        if (use_ds4) {
            const int16_t* ds = &DS4[(size_t)h * 7];
            for (int f = 0; f < 6; f++) {
                double dv = (double)ds[f] / 420.0;
                emit(nblocks, idx_ds4 + f, idx_ds4 + f, -dv);
            }
            for (int f = 0; f < 6; f++) {
                double dv = (double)ds[f] / 420.0;
                emit(nblocks, idx_ds4 + 6 + f, idx_ds4 + 6 + f, dv);
            }
        }
        if (use_f15) {
            const uint8_t* dg = &degF5[(size_t)h * NF15];
            const uint8_t* fl = &flatF5[(size_t)h * NF15];
            for (int f = 0; f < NF15; f++) {
                double v_lo = -((double)dg[f] - rho_lo * (double)fl[f]) / 105.0;
                emit(nblocks, idx_f15_lo + f, idx_f15_lo + f, v_lo);
            }
            if (use_zhi) {
                for (int f = 0; f < NF15; f++) {
                    double v_hi = -(rho_hi * (double)fl[f] - (double)dg[f]) / 105.0;
                    emit(nblocks, idx_f15_hi + f, idx_f15_hi + f, v_hi);
                }
            }
        }
        // (g) Full-spectrum rank-1 eigenvector bank on diagonal block (emitted in strictly ascending order!)
        if (n_rank1 > 0) {
            vector<double> r1_val(n_rank1, 0.0);
            // b=0..5
            for (int b = 0; b < 6; b++) {
                int m = n1[b]; if (m == 0) continue;
                const auto& gids = r1_gid[b];
                for (int k = 0; k < m; k++) {
                    double acc = 0.0;
                    for (int t = 0; t < 7; t++) acc += T6_r1[b][d6[t]][k];
                    r1_val[gids[k]] = -acc / 7.0;
                }
            }
            // b=6 (s=1)
            if (n1[6] > 0) {
                int m = n1[6];
                vector<double> acc(m, 0.0);
                const uint8_t* a1 = &A_s1[(size_t)h * 28];
                for (int j = 0; j < 7; j++) {
                    for (int i = 0; i <= j; i++) {
                        int cnt = a1[j*(j+1)/2 + i];
                        if (!cnt) continue;
                        double c = (double)cnt / 70.0;
                        const double* vi = &V1[6][(size_t)i * m];
                        const double* vj = &V1[6][(size_t)j * m];
                        for (int k = 0; k < m; k++) acc[k] += c * vi[k] * vj[k];
                    }
                }
                const auto& gids = r1_gid[6];
                for (int k = 0; k < m; k++) r1_val[gids[k]] = -acc[k];
            }
            // b=7,8 (s=3)
            for (int tm = 0; tm < 2; tm++) {
                int b = 7 + tm; int m = n1[b]; if (m == 0) continue;
                vector<double> acc(m, 0.0);
                const uint32_t* ps3 = &pack_s3[(size_t)h * 105];
                int na = (int)Vg_s3[tm].size();
                for (int c = 0; c < 105; c++) {
                    uint32_t pk = ps3[c]; if ((int)(pk >> 16) != tm) continue;
                    int f1 = (pk >> 8) & 255, f2 = pk & 255;
                    for (int g = 0; g < na; g++) {
                        const double* u1 = &Vg_s3[tm][g][(size_t)f1 * m];
                        const double* u2 = &Vg_s3[tm][g][(size_t)f2 * m];
                        for (int k = 0; k < m; k++) acc[k] += u1[k] * u2[k];
                    }
                }
                const auto& gids = r1_gid[b];
                for (int k = 0; k < m; k++) r1_val[gids[k]] = -acc[k] / 630.0;
            }
            // b=9..31 (s=5)
            {
                const uint32_t* ps5 = &pack_s5[(size_t)h * 21];
                uint32_t pmask = 0;
                for (int c = 0; c < 21; c++) {
                    int tid = ps5[c] >> 20;
                    if (n1[9 + tid] > 0) pmask |= (1U << tid);
                }
                for (int tid = 0; tid < 23; tid++) {
                    if (!((pmask >> tid) & 1U)) continue;
                    int b = 9 + tid; int m = n1[b];
                    vector<double> acc(m, 0.0);
                    int na = (int)Vg_s5[tid].size();
                    for (int c = 0; c < 21; c++) {
                        uint32_t pk = ps5[c]; if ((int)(pk >> 20) != tid) continue;
                        int fx = (pk >> 10) & 1023, fy = pk & 1023;
                        for (int g = 0; g < na; g++) {
                            const double* u1 = &Vg_s5[tid][g][(size_t)fx * m];
                            const double* u2 = &Vg_s5[tid][g][(size_t)fy * m];
                            for (int k = 0; k < m; k++) acc[k] += u1[k] * u2[k];
                        }
                    }
                    const auto& gids = r1_gid[b];
                    for (int k = 0; k < m; k++) r1_val[gids[k]] = -acc[k] / 2520.0;
                }
            }
            // b=32..35 (Var2_t4)
            {
                const uint32_t* pv = &pack_var4[(size_t)h * 35];
                uint32_t pmask = 0;
                for (int c = 0; c < 35; c++) {
                    int tid = pv[c] >> 19;
                    if (n1[32 + tid] > 0) pmask |= (1U << tid);
                }
                for (int tid = 0; tid < 4; tid++) {
                    if (!((pmask >> tid) & 1U)) continue;
                    int b = 32 + tid; int m = n1[b];
                    vector<double> acc(m, 0.0);
                    int na = (int)Vg_v4[tid].size();
                    for (int c = 0; c < 35; c++) {
                        uint32_t pk = pv[c]; if ((int)(pk >> 19) != tid) continue;
                        int exyz = (pk >> 18) & 1;
                        double w = (rho_hi - (double)exyz) / 2520.0;
                        int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                        for (int g = 0; g < na; g++) {
                            const double* ua = &Vg_v4[tid][g][(size_t)fx * m];
                            const double* ub = &Vg_v4[tid][g][(size_t)fy * m];
                            const double* uc = &Vg_v4[tid][g][(size_t)fz * m];
                            for (int k = 0; k < m; k++) acc[k] += w * (ua[k]*ub[k] + ua[k]*uc[k] + ub[k]*uc[k]);
                        }
                    }
                    const auto& gids = r1_gid[b];
                    for (int k = 0; k < m; k++) r1_val[gids[k]] = -acc[k];
                }
            }
            for (int k = 0; k < n_rank1; k++) emit(nblocks, idx_r1 + k, idx_r1 + k, r1_val[k]);
        }

        line_bufs[wi] = move(s);
    }

    // Write output .dat-s file
    FILE* fp = fopen(argv[2], "wb");
    static char outbuf[1 << 22];
    setvbuf(fp, outbuf, _IOFBF, sizeof(outbuf));
    fprintf(fp, "%d\n%d\n", m_tot, nblocks);
    for (int k = 0; k < n_psd; k++) fprintf(fp, "%d ", rb[act_blks[k]]);
    fprintf(fp, "%d\n", -diag_sz);
    for (int wi = 0; wi < nw; wi++)
        fprintf(fp, "%.16g%c", (double)edge_cnt[W[wi]] / 35.0, (wi + 1 == m_tot) ? '\n' : ' ');
    for (int bi = 0; bi < n_box; bi++)
        fprintf(fp, "20.0%c", (nw + bi + 1 == m_tot) ? '\n' : ' ');
    fprintf(fp, "0 %d 1 1 -1.0\n", nblocks);
    if (trace_reg > 0.0) {
        // Normalize trace penalty by each block's exact flag-algebra denominator so all 36 blocks
        // have O(1) normalized trace (~2..15) instead of raw O(2520) scaling!
        auto blk_den = [](int b) -> double {
            if (b < 6) return 5040.0;
            if (b == 6) return 70.0;
            if (b <= 8) return 630.0;
            return 2520.0;
        };
        for (int k = 0; k < n_psd; k++) {
            int b = act_blks[k];
            int r = rb[b];
            double w_tr = trace_reg / blk_den(b);
            for (int p = 1; p <= r; p++)
                fprintf(fp, "0 %d %d %d %.16g\n", k + 1, p, p, -w_tr);
        }
        // Gentle L1 reg on tau4/z_lo/z_hi prevents unbounded blowup outside W
        double l1_reg = 0.01 * trace_reg;
        if (use_S) {
            fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_S, idx_S, -l1_reg);
            fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_S + 1, idx_S + 1, -l1_reg);
        }
        if (use_ds4) {
            for (int k = 0; k < 12; k++)
                fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_ds4 + k, idx_ds4 + k, -l1_reg);
        }
        if (use_f15) {
            for (int f = 0; f < NF15; f++)
                fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_f15_lo + f, idx_f15_lo + f, -l1_reg);
            if (use_zhi) {
                for (int f = 0; f < NF15; f++)
                    fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_f15_hi + f, idx_f15_hi + f, -l1_reg);
            }
        }
        if (n_rank1 > 0) {
            for (int k = 0; k < n_rank1; k++) {
                double w_tr = trace_reg / blk_den(r1_blk[k]);
                fprintf(fp, "0 %d %d %d %.16g\n", nblocks, idx_r1 + k, idx_r1 + k, -w_tr);
            }
        }
    }
    size_t tot_bytes = 0;
    for (int wi = 0; wi < nw; wi++) {
        fwrite(line_bufs[wi].data(), 1, line_bufs[wi].size(), fp);
        tot_bytes += line_bufs[wi].size();
    }
    // Emit box constraints: t_i + s_box_i = 20.0 (eliminates free-variable recession ray!)
    int b_row = nw + 1;
    if (use_S) {
        for (int k = 0; k < 2; k++) {
            fprintf(fp, "%d %d %d %d 1.0\n", b_row, nblocks, idx_S + k, idx_S + k);
            fprintf(fp, "%d %d %d %d 1.0\n", b_row, nblocks, idx_S + 2 + k, idx_S + 2 + k);
            b_row++;
        }
    }
    if (use_ds4) {
        for (int k = 0; k < 12; k++) {
            fprintf(fp, "%d %d %d %d 1.0\n", b_row, nblocks, idx_ds4 + k, idx_ds4 + k);
            fprintf(fp, "%d %d %d %d 1.0\n", b_row, nblocks, idx_ds4 + 12 + k, idx_ds4 + 12 + k);
            b_row++;
        }
    }
    fclose(fp);

    double dt = chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    cout << "[WRITE_SUBSPACE] Wrote " << argv[2] << " (" << (tot_bytes / (1024.0*1024.0)) << " MB) | nw=" << nw
         << " | n_psd=" << n_psd << " | diag_sz=" << diag_sz << " | " << dt << "s\n";
    return 0;
}
