#include <omp.h>
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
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
#include <numeric>
#include <string>
#include <algorithm>

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// 100% ZERO-FLOAT 128-BIT EXACT INTEGER VERIFIER FOR n=7 K_4^(3)-FREE CERTIFICATES!
// Verifies Q_b^{int} = sum_r a_{b,r} a_{b,r}^T >= 0 (PSD BY CONSTRUCTION!)
// and computes exact integer numerator LHS(h) over common denominator D_comb * M^2
// across ALL 1,295,600 K_4^(3)-free 7-vertex models!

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

struct Ord6Block {
    int nf, denom;
    vector<array<int32_t,4>> ent;
};

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: certify_k4_n7_exact <cert_int.bin> [out_summary.json] [out_lhs_dump.bin]\n";
        return 1;
    }
    if (getenv("OMP_NUM_THREADS") == nullptr) omp_set_num_threads(omp_get_max_threads());
    auto T0 = chrono::steady_clock::now();

    // 1. Load n=6 and n=7 tables
    int32_t N6, N7, NF15;
    vector<int32_t> S6_vec;
    vector<Ord6Block> ord6(6);
    {
        ifstream in(turan_data_path("k4_n6_lab.bin"), ios::binary);
        CHECK_OR_DIE(in.good());
        int32_t N6b; in.read((char*)&N6b, 4);
        in.seekg(8LL * N6b + 4LL * N6b, ios::cur);
        S6_vec.resize(N6b); in.read((char*)S6_vec.data(), 4LL * N6b);
        int32_t NF14; in.read((char*)&NF14, 4);
        in.seekg(8LL * NF14 * N6b, ios::cur);
        int32_t NT6; in.read((char*)&NT6, 4); CHECK_OR_DIE(NT6 == 6);
        for (int b = 0; b < 6; b++) {
            int32_t sl; in.read((char*)&sl, 4); in.seekg(sl, ios::cur);
            int32_t nf, denom, nnz;
            in.read((char*)&nf, 4); in.read((char*)&denom, 4); in.read((char*)&nnz, 4);
            ord6[b].nf = nf; ord6[b].denom = denom;
            ord6[b].ent.resize(nnz);
            in.read((char*)ord6[b].ent.data(), 16LL * nnz);
        }
    }

    vector<uint64_t> m6, m7;
    vector<uint8_t> edge_cnt, A_s1, flatF5, degF5;
    vector<uint16_t> del6;
    vector<uint32_t> pack_s3, pack_s5, pack_var4;
    vector<int16_t> DS4;
    int nf35[2], nf45[4], nf56[23];
    vector<vector<int>> aut35[2], aut45[4], aut56[23];
    int blk_dim[36];
    for (int b = 0; b < 6; b++) blk_dim[b] = ord6[b].nf;
    blk_dim[6] = 7;

    {
        ifstream in(turan_data_path("k4_n7_tables.bin"), ios::binary);
        CHECK_OR_DIE(in.good());
        in.read((char*)&N6, 4); in.read((char*)&N7, 4); in.read((char*)&NF15, 4);
        m6.resize(N6); in.read((char*)m6.data(), 8LL * N6);
        m7.resize(N7); in.read((char*)m7.data(), 8LL * N7);
        edge_cnt.resize(N7); in.read((char*)edge_cnt.data(), N7);
        del6.resize((size_t)N7 * 7); in.read((char*)del6.data(), 2LL * N7 * 7);
        A_s1.resize((size_t)N7 * 28); in.read((char*)A_s1.data(), 1LL * N7 * 28);
        for (int tm = 0; tm < 2; tm++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf35[tm] = nf; blk_dim[7 + tm] = nf;
            aut35[tm].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut35[tm][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 4; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf45[tid] = nf; blk_dim[32 + tid] = nf;
            aut45[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut45[tid][g].data(), 4LL * nf);
        }
        for (int tid = 0; tid < 23; tid++) {
            int32_t nf, na; in.read((char*)&nf, 4); in.read((char*)&na, 4);
            nf56[tid] = nf; blk_dim[9 + tid] = nf;
            aut56[tid].resize(na, vector<int>(nf));
            for (int g = 0; g < na; g++) in.read((char*)aut56[tid][g].data(), 4LL * nf);
        }
        pack_s3.resize((size_t)N7 * 105); in.read((char*)pack_s3.data(), 4LL * N7 * 105);
        pack_s5.resize((size_t)N7 * 21); in.read((char*)pack_s5.data(), 4LL * N7 * 21);
        DS4.resize((size_t)N7 * 7); in.read((char*)DS4.data(), 2LL * N7 * 7);
        flatF5.resize((size_t)N7 * NF15); in.read((char*)flatF5.data(), 1LL * N7 * NF15);
        degF5.resize((size_t)N7 * NF15); in.read((char*)degF5.data(), 1LL * N7 * NF15);
        pack_var4.resize((size_t)N7 * 35); in.read((char*)pack_var4.data(), 4LL * N7 * 35);
    }

    // 2. Load exact integer certificate cert_int.bin!
    int64_t M_scale, p_lo, q_lo, p_hi, q_hi, tau_S_int;
    int64_t tau4_int[7];
    vector<int64_t> z_lo_int(NF15), z_hi_int(NF15);
    vector<vector<__int128>> Q_int(36);
    int tot_factors = 0;
    {
        ifstream cinf(argv[1], ios::binary);
        CHECK_OR_DIE(cinf.good());
        cinf.read((char*)&M_scale, 8);
        cinf.read((char*)&p_lo, 8); cinf.read((char*)&q_lo, 8);
        cinf.read((char*)&p_hi, 8); cinf.read((char*)&q_hi, 8);
        cinf.read((char*)&tau_S_int, 8);
        cinf.read((char*)tau4_int, 8 * 7);
        cinf.read((char*)z_lo_int.data(), 8 * NF15);
        cinf.read((char*)z_hi_int.data(), 8 * NF15);
        // Hostile nonnegativity check on z_lo_int and z_hi_int!
        for (int f = 0; f < NF15; f++) {
            CHECK_OR_DIE(z_lo_int[f] >= 0 && z_hi_int[f] >= 0);
        }
        for (int b = 0; b < 36; b++) {
            int32_t kb, db;
            cinf.read((char*)&kb, 4); cinf.read((char*)&db, 4);
            CHECK_OR_DIE(db == blk_dim[b]);
            tot_factors += kb;
            if (kb > 0) {
                vector<int64_t> F((size_t)kb * db);
                cinf.read((char*)F.data(), 8LL * kb * db);
                Q_int[b].assign((size_t)db * db, 0);
                // Exact integer Gram matrix Q_int = F^T F >= 0 (PSD BY CONSTRUCTION!)
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < db; i++) {
                    for (int j = i; j < db; j++) {
                        __int128 s = 0;
                        for (int r = 0; r < kb; r++) {
                            s += (__int128)F[(size_t)r * db + i] * (__int128)F[(size_t)r * db + j];
                        }
                        Q_int[b][(size_t)i * db + j] = s;
                        Q_int[b][(size_t)j * db + i] = s;
                    }
                }
            }
        }
    }

    __int128 M2 = (__int128)M_scale * (__int128)M_scale;
    __int128 D_comb = 5040;
    D_comb = i128_lcm(D_comb, (__int128)105 * q_lo);
    D_comb = i128_lcm(D_comb, (__int128)2520 * q_hi);
    __int128 DENOM_TOT = D_comb * M2;

    cout << "[EXACT] M=" << M_scale << " | rho_lo=" << p_lo << "/" << q_lo
         << " | rho_hi=" << p_hi << "/" << q_hi << " | tot_factors=" << tot_factors
         << " | D_comb=" << i128_to_str(D_comb) << "\n";

    // Precompute exact integer c6_int[N6] (denominator 720 * M^2 -> multiply by D_comb / 5040!)
    vector<__int128> c6_int(N6, 0);
    if (tau_S_int != 0) {
        for (int h = 0; h < N6; h++) c6_int[h] += (__int128)tau_S_int * (__int128)S6_vec[h];
    }
    for (int b = 0; b < 6; b++) {
        if (Q_int[b].empty()) continue;
        int d = ord6[b].nf;
        CHECK_OR_DIE(ord6[b].denom == 720);
        for (const auto& e : ord6[b].ent) {
            c6_int[e[0]] += Q_int[b][(size_t)e[1] * d + e[2]] * (__int128)e[3];
        }
    }

    // Symmetrize Q_int for s=3, s=5, Var2_t4 in exact __int128!
    auto sym128 = [&](int d, const vector<__int128>& Q, const vector<vector<int>>& auts) {
        vector<__int128> Qh((size_t)d * d, 0);
        for (const auto& g : auts) {
            for (int i = 0; i < d; i++) {
                int gi = g[i];
                for (int j = 0; j < d; j++) Qh[(size_t)i * d + j] += Q[(size_t)gi * d + g[j]];
            }
        }
        return Qh;
    };

    vector<__int128> Qh_s3[2], Qh_s5[23], Qh_v4[4];
    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < 29; idx++) {
        if (idx < 2) {
            if (!Q_int[7 + idx].empty()) Qh_s3[idx] = sym128(nf35[idx], Q_int[7 + idx], aut35[idx]);
        } else if (idx < 25) {
            int t = idx - 2;
            if (!Q_int[9 + t].empty()) Qh_s5[t] = sym128(nf56[t], Q_int[9 + t], aut56[t]);
        } else {
            int t = idx - 25;
            if (!Q_int[32 + t].empty()) Qh_v4[t] = sym128(nf45[t], Q_int[32 + t], aut45[t]);
        }
    }

    __int128 m_edge = (D_comb / 35) * M2;
    __int128 m_c6   = D_comb / 5040;
    __int128 m_s1   = D_comb / 70;
    __int128 m_s3   = D_comb / 630;
    __int128 m_s5   = D_comb / 2520;
    __int128 m_v4   = D_comb / ((__int128)2520 * q_hi);
    __int128 m_ds4  = D_comb / 420;
    __int128 m_f5lo = D_comb / ((__int128)105 * q_lo);
    __int128 m_f5hi = D_comb / ((__int128)105 * q_hi);

    // Exact s=1 Q_6 array
    __int128 Qs1_int[28] = {0};
    bool has_s1 = !Q_int[6].empty();
    if (has_s1) {
        for (int j = 0; j < 7; j++) for (int i = 0; i <= j; i++)
            Qs1_int[j*(j+1)/2 + i] = Q_int[6][i * 7 + j];
    }

    // 3. EXACT 128-BIT INTEGER EVALUATION OVER ALL 1,295,600 MODELS!
    vector<__int128> lhs_int(N7);
    #pragma omp parallel for schedule(static)
    for (int h = 0; h < N7; h++) {
        __int128 val = (__int128)edge_cnt[h] * m_edge;

        // 6-vertex blocks + S
        const uint16_t* d6 = &del6[(size_t)h * 7];
        __int128 s6 = c6_int[d6[0]] + c6_int[d6[1]] + c6_int[d6[2]] + c6_int[d6[3]]
                    + c6_int[d6[4]] + c6_int[d6[5]] + c6_int[d6[6]];
        val += s6 * m_c6;

        // s=1
        if (has_s1) {
            const uint8_t* a1 = &A_s1[(size_t)h * 28];
            __int128 s1 = 0;
            for (int k = 0; k < 28; k++) s1 += Qs1_int[k] * (__int128)a1[k];
            val += s1 * m_s1;
        }

        // s=3
        {
            const uint32_t* ps3 = &pack_s3[(size_t)h * 105];
            __int128 s3 = 0;
            for (int k = 0; k < 105; k++) {
                uint32_t pk = ps3[k]; int tm = pk >> 16;
                if (!Qh_s3[tm].empty()) {
                    int f1 = (pk >> 8) & 255, f2 = pk & 255;
                    s3 += Qh_s3[tm][(size_t)f1 * nf35[tm] + f2];
                }
            }
            val += s3 * m_s3;
        }

        // s=5
        {
            const uint32_t* ps5 = &pack_s5[(size_t)h * 21];
            __int128 s5 = 0;
            for (int k = 0; k < 21; k++) {
                uint32_t pk = ps5[k]; int tid = pk >> 20;
                if (!Qh_s5[tid].empty()) {
                    int fx = (pk >> 10) & 1023, fy = pk & 1023;
                    s5 += Qh_s5[tid][(size_t)fx * nf56[tid] + fy];
                }
            }
            val += s5 * m_s5;
        }

        // Var2_t4
        {
            const uint32_t* pv = &pack_var4[(size_t)h * 35];
            __int128 sv = 0;
            for (int k = 0; k < 35; k++) {
                uint32_t pk = pv[k]; int tid = pk >> 19;
                if (!Qh_v4[tid].empty()) {
                    int exyz = (pk >> 18) & 1;
                    int fx = (pk >> 12) & 63, fy = (pk >> 6) & 63, fz = pk & 63;
                    int nf = nf45[tid];
                    __int128 qsum = Qh_v4[tid][fx*nf+fy] + Qh_v4[tid][fx*nf+fz] + Qh_v4[tid][fy*nf+fz];
                    sv += ((__int128)p_hi - (__int128)exyz * (__int128)q_hi) * qsum;
                }
            }
            val += sv * m_v4;
        }

        // DS4
        {
            const int16_t* ds = &DS4[(size_t)h * 7];
            __int128 sd = 0;
            for (int f = 0; f < 7; f++) sd += (__int128)tau4_int[f] * (__int128)ds[f];
            val += sd * m_ds4;
        }

        // F15
        {
            const uint8_t* dg = &degF5[(size_t)h * NF15];
            const uint8_t* fl = &flatF5[(size_t)h * NF15];
            __int128 slo = 0, shi = 0;
            for (int f = 0; f < NF15; f++) {
                if (z_lo_int[f]) slo += (__int128)z_lo_int[f] * ((__int128)q_lo * dg[f] - (__int128)p_lo * fl[f]);
                if (z_hi_int[f]) shi += (__int128)z_hi_int[f] * ((__int128)p_hi * fl[f] - (__int128)q_hi * dg[f]);
            }
            val += slo * m_f5lo + shi * m_f5hi;
        }

        lhs_int[h] = val;
    }

    __int128 max_lhs = lhs_int[0];
    int argmax = 0;
    for (int h = 1; h < N7; h++) {
        if (lhs_int[h] > max_lhs) { max_lhs = lhs_int[h]; argmax = h; }
    }

    unsigned __int128 g = u128_gcd((unsigned __int128)(max_lhs < 0 ? -max_lhs : max_lhs), (unsigned __int128)DENOM_TOT);
    __int128 num_red = max_lhs / (__int128)g;
    __int128 den_red = DENOM_TOT / (__int128)g;
    long double dec_bound = (long double)max_lhs / (long double)DENOM_TOT;

    // 4. Auxiliary floating-point 6-construction density-5/9 litmus check (exact 256-bit integer litmus is verified in hostile_audit_n7.cpp).
    // When rho_lo > 5/9 (Deterministic Interval Dichotomy mode), add back the exact nonnegative shift
    // (rho_lo - 5/9) * sum_f z_lo[f] * flatF5[h][f] / 105 so every 5/9 construction still satisfies >= 5/9!
    double min_lit = 1e9;
    long double shift_lo = max(0.0L, (long double)p_lo / (long double)q_lo - 5.0L / 9.0L);
    {
        ifstream lin(turan_data_path("litmus_n7_dists.bin"), ios::binary);
        int32_t NC; lin.read((char*)&NC, 4);
        for (int c = 0; c < NC; c++) {
            int32_t sl; lin.read((char*)&sl, 4); string nm(sl, ' '); lin.read(&nm[0], sl);
            int32_t ns; lin.read((char*)&ns, 4);
            long double ev = 0.0L, ev_shift = 0.0L;
            for (int i = 0; i < ns; i++) {
                int32_t h; double p; lin.read((char*)&h, 4); lin.read((char*)&p, 8);
                ev += (long double)p * ((long double)lhs_int[h] / (long double)DENOM_TOT);
                if (shift_lo > 0.0L) {
                    long double fl_sum = 0.0L;
                    const uint8_t* fl = &flatF5[(size_t)h * NF15];
                    for (int f = 0; f < NF15; f++) if (z_lo_int[f]) fl_sum += ((long double)z_lo_int[f] / (long double)M2) * (long double)fl[f];
                    ev_shift += (long double)p * shift_lo * fl_sum / 105.0L;
                }
            }
            long double ev59 = ev + ev_shift;
            min_lit = min(min_lit, (double)ev59);
            cout << "  [AUX-FP LITMUS 5/9] " << nm << " -> E[LHS@5/9] = " << (double)ev59
                 << (shift_lo > 0.0L ? (string(" (raw=") + to_string((double)ev) + ")") : "") << "\n";
            CHECK_OR_DIE(ev59 >= 5.0L / 9.0L - 1e-11L);
        }
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    cout.precision(15);
    cout << "====================================================================\n";
    cout << "[ZERO-FLOAT EXACT CERTIFIED BOUND OVER ALL 1,295,600 n=7 MODELS!!]\n";
    cout << "  Exact Rational (raw)     : " << i128_to_str(max_lhs) << " / " << i128_to_str(DENOM_TOT) << "\n";
    cout << "  Exact Rational (reduced) : " << i128_to_str(num_red) << " / " << i128_to_str(den_red) << "\n";
    cout << "  Decimal Bound            : " << (double)dec_bound << "\n";
    cout << "  Argmax Model h           : " << argmax << " (mask=" << m7[argmax] << ", edges=" << (int)edge_cnt[argmax] << ")\n";
    cout << "  Min 5/9 Litmus E[LHS]    : " << min_lit << " (must be >= 0.555555555556)\n";
    cout << "  Verified in              : " << dt << "s (0 floats used in bound!)\n";
    cout << "====================================================================\n";

    if (argc >= 3) {
        ofstream jf(argv[2]);
        jf << "{\n";
        jf << "  \"raw_num\": \"" << i128_to_str(max_lhs) << "\",\n";
        jf << "  \"raw_den\": \"" << i128_to_str(DENOM_TOT) << "\",\n";
        jf << "  \"red_num\": \"" << i128_to_str(num_red) << "\",\n";
        jf << "  \"red_den\": \"" << i128_to_str(den_red) << "\",\n";
        jf.precision(16);
        jf << "  \"decimal\": " << (double)dec_bound << ",\n";
        jf << "  \"argmax_h\": " << argmax << ",\n";
        jf << "  \"argmax_mask\": " << m7[argmax] << ",\n";
        jf << "  \"tot_factors\": " << tot_factors << ",\n";
        jf << "  \"M_scale\": " << M_scale << ",\n";
        jf << "  \"rho_lo\": \"" << p_lo << "/" << q_lo << "\",\n";
        jf << "  \"rho_hi\": \"" << p_hi << "/" << q_hi << "\",\n";
        jf << "  \"min_litmus_59\": " << min_lit << "\n";
        jf << "}\n";
    }
    if (argc >= 4) {
        ofstream df(argv[3], ios::binary);
        CHECK_OR_DIE(df.good());
        int64_t den_lo = (int64_t)(unsigned __int128)DENOM_TOT;
        int64_t den_hi = (int64_t)((unsigned __int128)DENOM_TOT >> 64);
        df.write((char*)&den_lo, 8);
        df.write((char*)&den_hi, 8);
        df.write((char*)&N7, 4);
        df.write((char*)lhs_int.data(), (streamsize)((size_t)N7 * sizeof(__int128)));
    }
    return 0;
}
