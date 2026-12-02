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

using namespace std;

#include <cstdlib>
static string turan_data_path(const string& rel) {
    const char* d = getenv("TURAN_DATA_DIR");
    return string(d ? d : "./data") + "/" + rel;
}

// Enumerate ALL K_4^(3)-free 3-graphs on n=6 (expected: 964) with brute-force S_6 canonicalization,
// build ALL ordinary blocks (s=0,2,4), ALL 1-flags F^1_4 (7 flags -> Deg-Stat),
// ALL Var2 cones at n=6 (t=3 m=0 [8x8], t=3 m=1 [7x7], t=1 ext=1 [2x2]),
// and dump to k4_n6_lab.bin for Clarabel ablation + 14-construction 5/9 litmus audit!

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

uint64_t canon_n(const Env& env, uint64_t m) {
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

int main() {
    auto T0 = chrono::steady_clock::now();
    vector<uint64_t> prev = {0, 1}; // n=3: 2 models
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
                if (ok) cur.insert(canon_n(env, m));
            }
        }
        prev.assign(cur.begin(), cur.end());
        cout << "n=" << n << ": " << prev.size() << " K4_3-free models\n";
    }
    int N6 = (int)prev.size();
    Env env6(6);

    // 1. ALL 1-flags F^1_4 (1 root=0, 3 non-roots={1,2,3})
    Env env4(4);
    auto canon_f14 = [&](uint64_t m) {
        int p[4]={0,1,2,3};
        uint64_t best = UINT64_MAX;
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
    vector<uint64_t> f14;
    {
        set<uint64_t> s;
        for (uint64_t m=0; m<15; m++) s.insert(canon_f14(m));
        f14.assign(s.begin(), s.end());
    }
    int NF14 = (int)f14.size();
    unordered_map<uint64_t, int> f14_id;
    for (int i=0;i<NF14;i++) f14_id[f14[i]] = i;
    cout << "NF14 (1-flags on 4 verts) = " << NF14 << "\n";

    vector<int32_t> degF(NF14 * N6, 0), flatF(NF14 * N6, 0);
    vector<int32_t> S_vec(N6, 0), edge_cnt(N6, 0);

    vector<array<int,6>> perms6;
    { int p[6]={0,1,2,3,4,5}; do { perms6.push_back({p[0],p[1],p[2],p[3],p[4],p[5]}); } while(next_permutation(p,p+6)); }

    for (int h=0; h<N6; h++) {
        uint64_t H = prev[h];
        edge_cnt[h] = __builtin_popcountll(H);
        int r2 = 0, dd = 0;
        for (auto& p : perms6) {
            int e1 = (H >> env6.tidx[p[0]][p[1]][p[2]]) & 1ULL;
            int e2 = (H >> env6.tidx[p[3]][p[4]][p[5]]) & 1ULL;
            int e3 = (H >> env6.tidx[p[0]][p[3]][p[4]]) & 1ULL;
            r2 += e1 * e2;
            dd += e1 * e3;
            uint64_t fm = 0;
            for (int t=0;t<4;t++) {
                auto& tr = env4.triples[t];
                if ((H >> env6.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]) & 1ULL) fm |= (1ULL << t);
            }
            int fid = f14_id[canon_f14(fm)];
            flatF[fid * N6 + h] += 1;
            if ((H >> env6.tidx[p[0]][p[4]][p[5]]) & 1ULL) degF[fid * N6 + h] += 1;
        }
        S_vec[h] = 3 * (r2 - dd); // denom = 720
    }

    struct Block {
        string name;
        int nf, denom;
        vector<array<int32_t,4>> ent;
    };
    vector<Block> ord_blocks;

    auto build_ord_block = [&](string name, int s, int l, uint64_t tmask) {
        Env env_s(s), env_l(l);
        int nt_s = (s >= 3) ? env_s.nt : 0;
        int nnew = env_l.nt - nt_s;
        set<uint64_t> flset;
        auto canon_flag = [&](uint64_t m) {
            int p[8]; for (int i=0;i<l;i++) p[i]=i;
            uint64_t best = UINT64_MAX;
            do {
                uint64_t nm = 0;
                for (int t=0;t<env_l.nt;t++) if ((m>>t)&1ULL) {
                    auto& tr = env_l.triples[t];
                    nm |= (1ULL << env_l.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]);
                }
                if (nm < best) best = nm;
            } while (next_permutation(p+s, p+l));
            return best;
        };
        for (uint64_t ext = 0; ext < (1ULL << nnew); ext++) {
            uint64_t m = tmask | (ext << nt_s);
            if (env_l.is_k4_free(m)) flset.insert(canon_flag(m));
        }
        vector<uint64_t> fls(flset.begin(), flset.end());
        unordered_map<uint64_t, int> flid;
        for (int i=0;i<(int)fls.size();i++) flid[fls[i]] = i;
        Block B; B.name = name; B.nf = (int)fls.size(); B.denom = 720;
        int k = l - s;
        for (int h=0; h<N6; h++) {
            uint64_t H = prev[h];
            map<pair<int,int>, int32_t> acc;
            for (auto& p : perms6) {
                if (s >= 3) {
                    uint64_t rm = 0;
                    for (int t=0;t<nt_s;t++) {
                        auto& tr = env_s.triples[t];
                        if ((H >> env6.tidx[p[tr[0]]][p[tr[1]]][p[tr[2]]]) & 1ULL) rm |= (1ULL << t);
                    }
                    if (rm != tmask) continue;
                }
                int v1[8], v2[8];
                for (int i=0;i<s;i++) v1[i] = v2[i] = p[i];
                for (int i=0;i<k;i++) { v1[s+i] = p[s+i]; v2[s+i] = p[s+k+i]; }
                uint64_t m1 = 0, m2 = 0;
                for (int t=0;t<env_l.nt;t++) {
                    auto& tr = env_l.triples[t];
                    if ((H >> env6.tidx[v1[tr[0]]][v1[tr[1]]][v1[tr[2]]]) & 1ULL) m1 |= (1ULL << t);
                    if ((H >> env6.tidx[v2[tr[0]]][v2[tr[1]]][v2[tr[2]]]) & 1ULL) m2 |= (1ULL << t);
                }
                int f1 = flid[canon_flag(m1)];
                int f2 = flid[canon_flag(m2)];
                if (f1 > f2) swap(f1, f2);
                acc[{f1, f2}] += 1;
            }
            for (auto& kv : acc) B.ent.push_back({h, kv.first.first, kv.first.second, kv.second});
        }
        cout << "Ord block " << name << ": nf=" << B.nf << ", nnz=" << B.ent.size() << "\n";
        ord_blocks.push_back(move(B));
    };

    build_ord_block("s0_l3", 0, 3, 0);
    build_ord_block("s2_l4", 2, 4, 0);
    build_ord_block("s4_l5_m0", 4, 5, 0);
    build_ord_block("s4_l5_m1", 4, 5, 1);
    build_ord_block("s4_l5_m2", 4, 5, 3);
    build_ord_block("s4_l5_m3", 4, 5, 7);

    struct VBlock {
        string name;
        int nf, denom;
        vector<array<int32_t,4>> entM, entC;
    };
    vector<VBlock> var_blocks;

    for (int tm = 0; tm <= 1; tm++) {
        vector<int> vbits;
        for (int b=0; b<8; b++) {
            if (tm == 1 && b == 7) continue;
            vbits.push_back(b);
        }
        int nf = (int)vbits.size();
        int b2i[8]; fill(b2i, b2i+8, -1);
        for (int i=0;i<nf;i++) b2i[vbits[i]] = i;
        VBlock VB; VB.name = "Var2_t3_m" + to_string(tm); VB.nf = nf; VB.denom = 720;
        for (int h=0; h<N6; h++) {
            uint64_t H = prev[h];
            map<pair<int,int>, int32_t> accM, accC;
            for (auto& p : perms6) {
                if (((H >> env6.tidx[p[0]][p[1]][p[2]]) & 1ULL) != (uint64_t)tm) continue;
                auto getb = [&](int x) {
                    return (int)(((H>>env6.tidx[p[0]][p[1]][x])&1ULL)
                               | (((H>>env6.tidx[p[0]][p[2]][x])&1ULL)<<1)
                               | (((H>>env6.tidx[p[1]][p[2]][x])&1ULL)<<2));
                };
                int f1 = b2i[getb(p[3])];
                int f2 = b2i[getb(p[4])];
                if (f1 > f2) swap(f1, f2);
                accM[{f1, f2}] += 1;
                if ((H >> env6.tidx[p[3]][p[4]][p[5]]) & 1ULL) accC[{f1, f2}] += 1;
            }
            for (auto& kv : accM) VB.entM.push_back({h, kv.first.first, kv.first.second, kv.second});
            for (auto& kv : accC) VB.entC.push_back({h, kv.first.first, kv.first.second, kv.second});
        }
        cout << "Var2 block " << VB.name << ": nf=" << VB.nf << ", nnzM=" << VB.entM.size() << ", nnzC=" << VB.entC.size() << "\n";
        var_blocks.push_back(move(VB));
    }

    {
        VBlock VB; VB.name = "Var2_t1_ext1"; VB.nf = 2; VB.denom = 720;
        for (int h=0; h<N6; h++) {
            uint64_t H = prev[h];
            map<pair<int,int>, int32_t> accM, accC;
            for (auto& p : perms6) {
                int f1 = (int)((H >> env6.tidx[p[0]][p[1]][p[2]]) & 1ULL);
                int f2 = (int)((H >> env6.tidx[p[0]][p[3]][p[4]]) & 1ULL);
                if (f1 > f2) swap(f1, f2);
                accM[{f1, f2}] += 1;
                if ((H >> env6.tidx[p[1]][p[3]][p[5]]) & 1ULL) accC[{f1, f2}] += 1;
            }
            for (auto& kv : accM) VB.entM.push_back({h, kv.first.first, kv.first.second, kv.second});
            for (auto& kv : accC) VB.entC.push_back({h, kv.first.first, kv.first.second, kv.second});
        }
        cout << "Var2 block " << VB.name << ": nf=" << VB.nf << ", nnzM=" << VB.entM.size() << ", nnzC=" << VB.entC.size() << "\n";
        var_blocks.push_back(move(VB));
    }

    ofstream out(turan_data_path("k4_n6_lab.bin"), ios::binary);
    auto wi32 = [&](int32_t v) { out.write((char*)&v, 4); };
    wi32(N6);
    out.write((char*)prev.data(), 8 * N6);
    out.write((char*)edge_cnt.data(), 4 * N6);
    out.write((char*)S_vec.data(), 4 * N6);
    wi32(NF14);
    out.write((char*)degF.data(), 4 * NF14 * N6);
    out.write((char*)flatF.data(), 4 * NF14 * N6);
    wi32((int32_t)ord_blocks.size());
    for (auto& B : ord_blocks) {
        wi32((int32_t)B.name.size()); out.write(B.name.data(), B.name.size());
        wi32(B.nf); wi32(B.denom); wi32((int32_t)B.ent.size());
        out.write((char*)B.ent.data(), 16LL * B.ent.size());
    }
    wi32((int32_t)var_blocks.size());
    for (auto& VB : var_blocks) {
        wi32((int32_t)VB.name.size()); out.write(VB.name.data(), VB.name.size());
        wi32(VB.nf); wi32(VB.denom);
        wi32((int32_t)VB.entM.size()); out.write((char*)VB.entM.data(), 16LL * VB.entM.size());
        wi32((int32_t)VB.entC.size()); out.write((char*)VB.entC.data(), 16LL * VB.entC.size());
    }
    out.close();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    cout << "Saved k4_n6_lab.bin in " << dt << "s!\n";
    return 0;
}
