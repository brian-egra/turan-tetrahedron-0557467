#!/usr/bin/env python3
"""
High-Speed 20-Core LP-CUT-CG Engine v3 (In-Place HiGHS deleteRows/deleteCols + Zero Cold Rebuilds!)
for n=7 K_4^(3)-free Turan Density pi(K_4^(3)).
"""
import os, sys, time, struct, ctypes, argparse
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import highspy

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
DATA_DIR = os.environ.get("TURAN_DATA_DIR", "./data")
BIN_DIR = os.environ.get("TURAN_BIN_DIR", "./build")

def load_lib(nthreads=20):
    lib = ctypes.CDLL(os.path.join(BIN_DIR, "libk4n7.so"))
    lib.k4_init.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int]
    lib.k4_get_meta.argtypes = [ctypes.POINTER(ctypes.c_int32)] * 4
    lib.k4_get_edge_density.argtypes = [ctypes.POINTER(ctypes.c_int32), ctypes.c_int, ctypes.POINTER(ctypes.c_double)]
    lib.k4_get_S_on_W.argtypes = [ctypes.POINTER(ctypes.c_int32), ctypes.c_int, ctypes.POINTER(ctypes.c_double)]
    lib.k4_get_DS4_on_W.argtypes = [ctypes.POINTER(ctypes.c_int32), ctypes.c_int, ctypes.POINTER(ctypes.c_double)]
    lib.k4_get_F15_on_W.argtypes = [ctypes.POINTER(ctypes.c_int32), ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)]
    lib.k4_build_M_all.argtypes = [
        ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_double),
        ctypes.c_int, ctypes.c_double, ctypes.POINTER(ctypes.POINTER(ctypes.c_double))
    ]
    lib.k4_eval_vecs_on_W.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_int,
        ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.c_double,
        ctypes.POINTER(ctypes.c_double)
    ]
    lib.k4_eval_all_cG.argtypes = [
        ctypes.POINTER(ctypes.POINTER(ctypes.c_double)),
        ctypes.c_double, ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.c_double, ctypes.POINTER(ctypes.c_double)
    ]
    rc = lib.k4_init(
        os.path.join(DATA_DIR, "k4_n6_lab.bin").encode(),
        os.path.join(DATA_DIR, "k4_n7_tables.bin").encode(),
        nthreads
    )
    assert rc == 0
    N6, N7, NF15 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    dims = (ctypes.c_int32 * 36)()
    lib.k4_get_meta(ctypes.byref(N6), ctypes.byref(N7), ctypes.byref(NF15), dims)
    return lib, N6.value, N7.value, NF15.value, [dims[b] for b in range(36)]

def load_litmus():
    dists = []
    with open(os.path.join(DATA_DIR, "litmus_n7_dists.bin"), "rb") as f:
        buf = f.read()
    off = 0
    NC = struct.unpack_from("<i", buf, off)[0]; off += 4
    for _ in range(NC):
        sl = struct.unpack_from("<i", buf, off)[0]; off += 4
        nm = buf[off:off+sl].decode(); off += sl
        ns = struct.unpack_from("<i", buf, off)[0]; off += 4
        hs = np.zeros(ns, dtype=np.int32)
        ps = np.zeros(ns, dtype=np.float64)
        for i in range(ns):
            hs[i], ps[i] = struct.unpack_from("<id", buf, off); off += 12
        dists.append((nm, hs, ps))
    return dists

def load_del6_first(N7):
    with open(os.path.join(DATA_DIR, "k4_n7_tables.bin"), "rb") as f:
        N6, N7b, NF15 = struct.unpack("<iii", f.read(12))
        assert N7b == N7
        f.seek(12 + 8*N6 + 8*N7 + N7)
        del6 = np.frombuffer(f.read(2*7*N7), dtype="<u2").reshape(N7, 7)
    return np.ascontiguousarray(del6[:, 0])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["jeong", "ds4", "full_interval", "full_fixed"], default="full_interval")
    ap.add_argument("--rho_lo", type=float, default=5.0/9.0)
    ap.add_argument("--rho_hi", type=float, default=0.5617)
    ap.add_argument("--use_var2", type=int, default=1)
    ap.add_argument("--use_f15", type=int, default=1)
    ap.add_argument("--use_zhi", type=int, default=1)
    ap.add_argument("--time_limit", type=float, default=600.0)
    ap.add_argument("--max_iters", type=int, default=10000)
    ap.add_argument("--out_dir", type=str, default="./run_v3")
    ap.add_argument("--warm_start", type=str, default="")
    ap.add_argument("--warm_active_only", type=int, default=1)
    ap.add_argument("--max_eigs_per_cg", type=int, default=80)
    ap.add_argument("--max_cuts_per_iter", type=int, default=400)
    ap.add_argument("--cut_tol", type=float, default=1e-7)
    ap.add_argument("--eig_tol", type=float, default=1e-7)
    ap.add_argument("--prune_streak", type=int, default=6)
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    T_start = time.time()
    lib, N6, N7, NF15, dims = load_lib(20)
    litmus = load_litmus()
    del6_0 = load_del6_first(N7)

    active_blocks = list(range(32))
    if args.use_var2 and args.mode in ("full_interval", "full_fixed"):
        active_blocks += [32, 33, 34, 35]
    use_S     = (args.mode == "jeong")
    use_ds4   = (args.mode in ("ds4", "full_interval", "full_fixed"))
    use_f15   = (args.use_f15 == 1 and args.mode in ("full_interval", "full_fixed"))
    f15_fixed = (args.mode == "full_fixed")
    use_zhi   = (args.use_zhi == 1 and use_f15 and not f15_fixed)

    print(f"[INIT v3] mode={args.mode} | blocks={len(active_blocks)} | S={use_S} DS4={use_ds4} "
          f"F15={use_f15}(fixed={f15_fixed}, zhi={use_zhi}) | rho=[{args.rho_lo:.10f}, {args.rho_hi:.10f}] "
          f"| time_limit={args.time_limit}s | prune_streak={args.prune_streak}", flush=True)

    all_idx = np.arange(N7, dtype=np.int32)
    all_ed = np.zeros(N7, dtype=np.float64)
    lib.k4_get_edge_density(all_idx.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), N7,
                            all_ed.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))

    W_set = set()
    litmus_union = set()
    for nm, hs, ps in litmus:
        for h in hs:
            W_set.add(int(h)); litmus_union.add(int(h))

    vecs_by_blk = [[] for _ in range(36)]
    if args.warm_start and os.path.exists(args.warm_start):
        ws = np.load(args.warm_start, allow_pickle=True)
        for h in ws["W"]: W_set.add(int(h))
        prefix = "F_" if args.warm_active_only else "V_"
        for b in active_blocks:
            key = f"{prefix}{b}"
            if key in ws and ws[key].size > 0:
                for row in ws[key]:
                    nrm = np.linalg.norm(row)
                    if nrm > 1e-12:
                        vecs_by_blk[b].append(np.ascontiguousarray(row / nrm, dtype=np.float64))
        print(f"[WARM] Loaded {len(W_set)} W models and {sum(len(v) for v in vecs_by_blk)} atoms ({prefix}*) from {args.warm_start}", flush=True)

    W = np.array(sorted(W_set), dtype=np.int32)
    in_W = np.zeros(N7, dtype=bool)
    in_W[W] = True

    n_base_rows = 1
    row_S_idx = -1; row_ds4_start = -1; row_f15_lo_start = -1; row_f15_hi_start = -1
    if use_S:
        row_S_idx = n_base_rows; n_base_rows += 1
    if use_ds4:
        row_ds4_start = n_base_rows; n_base_rows += 6
    if use_f15:
        if f15_fixed:
            row_f15_lo_start = n_base_rows; n_base_rows += (NF15 - 1)
        else:
            row_f15_lo_start = n_base_rows; n_base_rows += NF15
            if use_zhi:
                row_f15_hi_start = n_base_rows; n_base_rows += NF15

    atom_meta = [] # [block_id, zero_cg_streak]
    atom_vecs = []
    for b in active_blocks:
        for v in vecs_by_blk[b]:
            atom_meta.append([b, 0])
            atom_vecs.append(v)

    def eval_fixed_rows_for_W(W_sub):
        nw = len(W_sub)
        mat = np.zeros((n_base_rows, nw), dtype=np.float64)
        mat[0, :] = 1.0
        if use_S:
            sv = np.zeros(nw, dtype=np.float64)
            lib.k4_get_S_on_W(W_sub.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), nw,
                              sv.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
            mat[row_S_idx, :] = sv
        if use_ds4:
            ds = np.zeros(nw * 7, dtype=np.float64)
            lib.k4_get_DS4_on_W(W_sub.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), nw,
                                ds.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
            mat[row_ds4_start:row_ds4_start+6, :] = ds.reshape(nw, 7).T[:6, :]
        if use_f15:
            dg = np.zeros(nw * NF15, dtype=np.float64)
            fl = np.zeros(nw * NF15, dtype=np.float64)
            lib.k4_get_F15_on_W(W_sub.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), nw,
                                dg.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                                fl.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
            dg = dg.reshape(nw, NF15).T
            fl = fl.reshape(nw, NF15).T
            if f15_fixed:
                mat[row_f15_lo_start:row_f15_lo_start+NF15-1, :] = dg[:NF15-1, :] - args.rho_hi * fl[:NF15-1, :]
            else:
                mat[row_f15_lo_start:row_f15_lo_start+NF15, :] = dg - args.rho_lo * fl
                if use_zhi:
                    mat[row_f15_hi_start:row_f15_hi_start+NF15, :] = args.rho_hi * fl - dg
        return mat

    def build_fresh_lp(W_arr, atom_meta_list, atom_vecs_list):
        h = highspy.Highs()
        h.silent()
        h.setOptionValue("small_matrix_value", 1e-12)
        h.setOptionValue("primal_feasibility_tolerance", 1e-9)
        h.setOptionValue("dual_feasibility_tolerance", 1e-9)
        h.setOptionValue("threads", 1)
        # Fast cold-start via IPM + crossover to get an optimal simplex basis cleanly,
        # then switch to presolve="off" + simplex for blazing-fast warm-start updates!
        if len(atom_meta_list) >= 200:
            h.setOptionValue("solver", "ipm")
            h.setOptionValue("run_crossover", "on")
        else:
            h.setOptionValue("solver", "simplex")
        h.setOptionValue("presolve", "on")
        h.changeObjectiveSense(highspy.ObjSense.kMaximize)

        nw = len(W_arr)
        inf = highspy.kHighsInf
        costs = all_ed[W_arr]
        h.addCols(nw, costs, np.zeros(nw), np.full(nw, inf), 0,
                  np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=np.float64))

        base_mat = eval_fixed_rows_for_W(W_arr)
        for r in range(n_base_rows):
            row = base_mat[r]
            nz = np.flatnonzero(np.abs(row) > 1e-15).astype(np.int32)
            if r == 0:
                lb, ub = 1.0, 1.0
            elif r == row_S_idx or (use_ds4 and row_ds4_start <= r < row_ds4_start + 6) or (f15_fixed and row_f15_lo_start <= r < row_f15_lo_start + NF15 - 1):
                lb, ub = 0.0, 0.0
            else:
                lb, ub = 0.0, inf
            h.addRow(lb, ub, len(nz), nz, row[nz])

        if atom_meta_list:
            by_blk = [[] for _ in range(36)]
            for idx_a, (b, _) in enumerate(atom_meta_list): by_blk[b].append(idx_a)
            row_buf = [None] * len(atom_meta_list)
            for b in active_blocks:
                idxs = by_blk[b]
                if not idxs: continue
                V = np.ascontiguousarray(np.vstack([atom_vecs_list[i] for i in idxs]), dtype=np.float64)
                cols_out = np.zeros((len(idxs), nw), dtype=np.float64)
                lib.k4_eval_vecs_on_W(b, W_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), nw,
                                      V.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), len(idxs),
                                      args.rho_hi, cols_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
                for loc_i, orig_i in enumerate(idxs): row_buf[orig_i] = cols_out[loc_i]
            for row in row_buf:
                nz = np.flatnonzero(np.abs(row) > 1e-15).astype(np.int32)
                h.addRow(0.0, inf, len(nz), nz, row[nz])
        return h

    lp = build_fresh_lp(W, atom_meta, atom_vecs)
    M_mats = [np.zeros((dims[b], dims[b]), dtype=np.float64) for b in range(36)]
    M_ptrs = (ctypes.POINTER(ctypes.c_double) * 36)()
    for b in active_blocks: M_ptrs[b] = M_mats[b].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    cG_all = np.zeros(N7, dtype=np.float64)
    pool = ThreadPoolExecutor(max_workers=16)

    def eig_block(b):
        evals, evecs = np.linalg.eigh(M_mats[b])
        negs = []
        for k in range(min(8, len(evals))):
            if evals[k] < -args.eig_tol:
                negs.append((float(evals[k]), b, np.ascontiguousarray(evecs[:, k], dtype=np.float64)))
            else:
                break
        return b, float(evals[0]), negs

    U_best = 1e9
    B_last = 1e9
    cg_steps = 0
    t_lp_tot = 0.0; t_scan_tot = 0.0; t_eig_tot = 0.0
    W_zero_cg = np.zeros(len(W), dtype=np.int32)

    for it in range(1, args.max_iters + 1):
        if time.time() - T_start > args.time_limit:
            print(f"[STOP] Time limit {args.time_limit}s reached at iter {it} (cg_steps={cg_steps})!", flush=True)
            break

        t0 = time.time()
        lp.run()
        dt_lp = time.time() - t0
        t_lp_tot += dt_lp
        if it == 1:
            # Lock into warm-start simplex with presolve OFF for ALL subsequent incremental updates!
            lp.setOptionValue("solver", "simplex")
            lp.setOptionValue("presolve", "off")
        if lp.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            print(f"[WARN] iter {it}: HiGHS status={lp.getModelStatus()}, rebuilding...", flush=True)
            lp = build_fresh_lp(W, atom_meta, atom_vecs)
            lp.run()
            lp.setOptionValue("solver", "simplex")
            lp.setOptionValue("presolve", "off")
            if lp.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                print(f"[FATAL] HiGHS status={lp.getModelStatus()}", flush=True)
                break

        sol = lp.getSolution()
        y = np.array(sol.col_value, dtype=np.float64)
        rdual = np.array(sol.row_dual, dtype=np.float64)
        B = float(lp.getObjectiveValue())
        B_last = B

        tau_S = float(-rdual[row_S_idx]) if use_S else 0.0
        tau4 = np.zeros(7, dtype=np.float64)
        if use_ds4: tau4[:6] = -rdual[row_ds4_start:row_ds4_start+6]
        w_deg5 = np.zeros(NF15, dtype=np.float64)
        w_flat5 = np.zeros(NF15, dtype=np.float64)
        z_lo = np.zeros(NF15, dtype=np.float64)
        z_hi = np.zeros(NF15, dtype=np.float64)
        if use_f15:
            if f15_fixed:
                lam5 = -rdual[row_f15_lo_start:row_f15_lo_start+NF15-1]
                w_deg5[:NF15-1] = lam5
                w_flat5[:NF15-1] = -args.rho_hi * lam5
            else:
                z_lo = np.maximum(0.0, -rdual[row_f15_lo_start:row_f15_lo_start+NF15])
                if use_zhi:
                    z_hi = np.maximum(0.0, -rdual[row_f15_hi_start:row_f15_hi_start+NF15])
                w_deg5 = z_lo - z_hi
                w_flat5 = -args.rho_lo * z_lo + args.rho_hi * z_hi

        lambdas = np.maximum(0.0, -rdual[n_base_rows:])

        Q_mats = [None] * 36
        Q_ptrs = (ctypes.POINTER(ctypes.c_double) * 36)()
        by_blk_act = [[] for _ in range(36)]
        for idx_a, lam in enumerate(lambdas):
            if lam > 1e-14:
                by_blk_act[atom_meta[idx_a][0]].append((lam, atom_vecs[idx_a]))
        for b in active_blocks:
            if not by_blk_act[b]: continue
            V = np.vstack([np.sqrt(lam) * v for lam, v in by_blk_act[b]])
            Q = np.ascontiguousarray(V.T @ V, dtype=np.float64)
            Q_mats[b] = Q
            Q_ptrs[b] = Q.ctypes.data_as(ctypes.POINTER(ctypes.c_double))

        t1 = time.time()
        lib.k4_eval_all_cG(
            Q_ptrs, tau_S,
            tau4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if use_ds4 else None,
            w_deg5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if use_f15 else None,
            w_flat5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if use_f15 else None,
            args.rho_hi,
            cG_all.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
        )
        t_scan_tot += time.time() - t1

        U = float(cG_all.max())
        if it == 1:
            lit_min = min(float(np.dot(ps, cG_all[hs])) for _, hs, ps in litmus)
            print(f"  [AUDIT iter 1] B={B:.10f} | U={U:.10f} | max_W(cG)={cG_all[W].max():.10f} | err_W={abs(cG_all[W].max()-B):.2e} | min_litmus59={lit_min:.10f} | lp={dt_lp:.2f}s", flush=True)
            assert lit_min >= 5.0/9.0 - 1e-6

        saved = False
        if U < U_best - 1e-8:
            U_best = U
            saved = True
            save_dict = {
                "U": U, "B": B, "iter": it, "cg_steps": cg_steps, "mode": args.mode,
                "rho_lo": args.rho_lo, "rho_hi": args.rho_hi,
                "tau_S": tau_S, "tau4": tau4, "w_deg5": w_deg5, "w_flat5": w_flat5,
                "z_lo": z_lo, "z_hi": z_hi, "W": W, "y": y,
            }
            for b in active_blocks:
                if by_blk_act[b]:
                    save_dict[f"F_{b}"] = np.vstack([np.sqrt(lam) * v for lam, v in by_blk_act[b]])
                vlist_b = [atom_vecs[idx_a] for idx_a, (bk, _) in enumerate(atom_meta) if bk == b]
                if vlist_b:
                    save_dict[f"V_{b}"] = np.vstack(vlist_b)
            np.savez(os.path.join(args.out_dir, "best_cert.npz"), **save_dict)

        # Cutting planes BEFORE CG!
        viol_idx = np.flatnonzero((cG_all > B + args.cut_tol) & (~in_W))
        new_W = np.array([], dtype=np.int32)
        if len(viol_idx) > 0:
            if len(viol_idx) <= args.max_cuts_per_iter:
                new_W = np.sort(viol_idx).astype(np.int32)
            else:
                order = viol_idx[np.argsort(-cG_all[viol_idx])]
                picked = []
                seen_h6 = {}
                for h in order:
                    h6 = int(del6_0[h])
                    c = seen_h6.get(h6, 0)
                    if c < 2:
                        picked.append(int(h))
                        seen_h6[h6] = c + 1
                        if len(picked) >= args.max_cuts_per_iter:
                            break
                new_W = np.array(sorted(picked), dtype=np.int32)

        n_cuts = len(new_W)
        if n_cuts > 0:
            W = np.concatenate([W, new_W])
            in_W[new_W] = True
            W_zero_cg = np.concatenate([W_zero_cg, np.zeros(n_cuts, dtype=np.int32)])
            base_new = eval_fixed_rows_for_W(new_W)
            tot_rows = n_base_rows + len(atom_meta)
            col_mat = np.zeros((tot_rows, n_cuts), dtype=np.float64)
            col_mat[:n_base_rows, :] = base_new
            if atom_meta:
                by_blk = [[] for _ in range(36)]
                for idx_a, (b, _) in enumerate(atom_meta): by_blk[b].append(idx_a)
                for b in active_blocks:
                    idxs = by_blk[b]
                    if not idxs: continue
                    V = np.ascontiguousarray(np.vstack([atom_vecs[i] for i in idxs]), dtype=np.float64)
                    out_c = np.zeros((len(idxs), n_cuts), dtype=np.float64)
                    lib.k4_eval_vecs_on_W(b, new_W.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), n_cuts,
                                          V.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), len(idxs),
                                          args.rho_hi, out_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
                    for loc_i, orig_i in enumerate(idxs): col_mat[n_base_rows + orig_i, :] = out_c[loc_i]
            inf = highspy.kHighsInf
            for ci in range(n_cuts):
                col = col_mat[:, ci]
                nz = np.flatnonzero(np.abs(col) > 1e-15).astype(np.int32)
                lp.addCol(float(all_ed[new_W[ci]]), 0.0, inf, len(nz), nz, col[nz])
            if saved or it % 20 == 0:
                print(f"[it {it:4d} CUT | {time.time()-T_start:6.1f}s] B={B:.9f} | U={U:.9f} | U_best={U_best:.9f} | viol={len(viol_idx)} (+{n_cuts}) | |W|={len(W)} | |V|={len(atom_meta)} | lp={dt_lp:.2f}s", flush=True)
            continue

        # NO violated cuts -> CG step!
        cg_steps += 1
        # Update CG-level zero streaks (only at converged-W points!)
        for idx_a in range(len(atom_meta)):
            if lambdas[idx_a] > 1e-13: atom_meta[idx_a][1] = 0
            else: atom_meta[idx_a][1] += 1
        W_zero_cg = np.where((y > 1e-12) | (B - cG_all[W] < 5e-4), 0, W_zero_cg + 1)

        # IN-PLACE PRUNING OF DEAD ATOM ROWS (0 simplex iterations! Keeps |V| ultra-lean!)
        if cg_steps % 2 == 0 and len(atom_meta) > 500:
            del_a = [i for i, (b, st) in enumerate(atom_meta) if st >= args.prune_streak and lambdas[i] <= 1e-13]
            if len(del_a) >= 40:
                del_rows = np.array([n_base_rows + i for i in del_a], dtype=np.int32)
                st_del = lp.deleteRows(len(del_rows), del_rows)
                if st_del == highspy.HighsStatus.kOk:
                    del_set = set(del_a)
                    atom_meta = [atom_meta[i] for i in range(len(atom_meta)) if i not in del_set]
                    atom_vecs = [atom_vecs[i] for i in range(len(atom_vecs)) if i not in del_set]
                    # Also check if we can prune very stale slack columns from W (non-basic y_G == 0!)
                    if len(W) > 6000:
                        del_c = [i for i in range(len(W)) if W_zero_cg[i] >= 12 and y[i] <= 1e-13 and int(W[i]) not in litmus_union]
                        if len(del_c) >= 200:
                            del_cols = np.array(del_c, dtype=np.int32)
                            if lp.deleteCols(len(del_cols), del_cols) == highspy.HighsStatus.kOk:
                                for i in del_c: in_W[W[i]] = False
                                keep_c = np.ones(len(W), dtype=bool); keep_c[del_c] = False
                                W = np.ascontiguousarray(W[keep_c], dtype=np.int32)
                                W_zero_cg = W_zero_cg[keep_c]
                                y = y[keep_c]

        t2 = time.time()
        nz_y = np.flatnonzero(y > 1e-13)
        W_nz = np.ascontiguousarray(W[nz_y], dtype=np.int32)
        y_nz = np.ascontiguousarray(y[nz_y], dtype=np.float64)
        lib.k4_build_M_all(W_nz.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                           y_nz.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                           len(W_nz), args.rho_hi, M_ptrs)
        all_negs = []
        min_eig_all = 0.0
        for fut in [pool.submit(eig_block, b) for b in active_blocks]:
            b, me, negs = fut.result()
            if me < min_eig_all: min_eig_all = me
            all_negs.extend(negs)
        t_eig_tot += time.time() - t2

        all_negs.sort(key=lambda x: x[0])
        chosen = all_negs[:args.max_eigs_per_cg]

        dt = time.time() - T_start
        n_act = sum(len(by_blk_act[b]) for b in active_blocks)
        n_v2 = sum(len(by_blk_act[b]) for b in range(32, 36))
        lit_min = min(float(np.dot(ps, cG_all[hs])) for _, hs, ps in litmus)
        print(f"[it {it:4d} CG#{cg_steps:3d} | {dt:6.1f}s] B={B:.9f} | U={U:.9f} | U_best={U_best:.9f} | minEig={min_eig_all:+.2e} "
              f"| |W|={len(W)} | |V|={len(atom_meta)} (act={n_act}, var2={n_v2}, +{len(chosen)}) | lit59={lit_min:.7f} "
              f"| t(lp/sc/eg)={t_lp_tot:.1f}/{t_scan_tot:.1f}/{t_eig_tot:.1f}s", flush=True)

        if U - B <= args.cut_tol and min_eig_all >= -args.eig_tol:
            print(f"[CONVERGED!!] cg={cg_steps}, B={B:.10f}, U={U:.10f}, U_best={U_best:.10f}, minEig={min_eig_all:.2e}", flush=True)
            break
        if not chosen:
            print(f"[STOP] No negative eigenvalues < -{args.eig_tol}, stopping at U_best={U_best:.10f}", flush=True)
            break

        nw = len(W); inf = highspy.kHighsInf
        by_blk_new = [[] for _ in range(36)]
        for _, b, v in chosen: by_blk_new[b].append(v)
        for b in active_blocks:
            vlist = by_blk_new[b]
            if not vlist: continue
            V = np.ascontiguousarray(np.vstack(vlist), dtype=np.float64)
            out_r = np.zeros((len(vlist), nw), dtype=np.float64)
            lib.k4_eval_vecs_on_W(b, W.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)), nw,
                                  V.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), len(vlist),
                                  args.rho_hi, out_r.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
            for vi, v in enumerate(vlist):
                row = out_r[vi]
                nz = np.flatnonzero(np.abs(row) > 1e-15).astype(np.int32)
                lp.addRow(0.0, inf, len(nz), nz, row[nz])
                atom_meta.append([b, 0])
                atom_vecs.append(v)

    pool.shutdown()
    print(f"[DONE] Final U_best = {U_best:.10f} (B_last = {B_last:.10f}) in {time.time()-T_start:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
