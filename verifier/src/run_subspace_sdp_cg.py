#!/usr/bin/env python3
"""
HYBRID SUBSPACE-PSD + FULL-SPECTRUM RANK-1 EIGENVECTOR BANK ENGINE (n=7 K_4^(3)-free)!
Optimizes:
  Q_b = U_b R_b U_b^T  +  sum_{k: b_k=b} c_k v_k v_k^T   (>= 0 by construction!)
where:
  - R_b >= 0 is a FULL r_b x r_b PSD matrix in the core orthonormal subspace U_b, AND
  - c_k >= 0 are up to 3,000+ full-spectrum rank-1 tail eigenvectors in the BLAS3-accelerated DIAG block!
Solved via OpenMP BLAS3 dgemm_ csdp_turbo (both MATRIX and DIAG blocks BLAS3-accelerated!)
+ 0.18s full 1,295,600-model C++ scan!
Supports BOTH Picard bootstrapping AND Deterministic Interval Dichotomy ([T, rho_hi] -> pi <= max(T, U))!
"""
import os, sys, time, struct, ctypes, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor
import numpy as np

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
BIN_DIR = os.environ.get("TURAN_BIN_DIR", "./build")
CSDP_BIN = os.environ.get("CSDP_BIN", os.path.join(BIN_DIR, "csdp_turbo"))

from solve_n7 import load_lib, load_litmus, load_del6_first

def qr_orthonormalize(mats_list, d, max_cols):
    rows = []
    for m in mats_list:
        if m is None or m.size == 0: continue
        if m.ndim == 1: rows.append(m.reshape(1, d))
        else: rows.append(m)
    if not rows:
        return np.zeros((d, 0), dtype=np.float64)
    M = np.vstack(rows)
    _, S, Vt = np.linalg.svd(M, full_matrices=False)
    if S.size == 0 or S[0] < 1e-13:
        return np.zeros((d, 0), dtype=np.float64)
    keep = S > 1e-10 * S[0]
    Vt = Vt[keep]
    if Vt.shape[0] > max_cols:
        Vt = Vt[:max_cols]
    return np.ascontiguousarray(Vt.T, dtype=np.float64)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--warm_start", type=str, required=True)
    ap.add_argument("--rho_lo", type=float, default=5.0/9.0)
    ap.add_argument("--rho_hi", type=float, default=0.5617)
    ap.add_argument("--use_S", type=int, default=0)
    ap.add_argument("--use_ds4", type=int, default=1)
    ap.add_argument("--use_f15", type=int, default=1)
    ap.add_argument("--use_zhi", type=int, default=1)
    ap.add_argument("--use_var2", type=int, default=1)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--max_r_small", type=int, default=36)
    ap.add_argument("--max_r_s3", type=int, default=44)
    ap.add_argument("--max_r_s5", type=int, default=24)
    ap.add_argument("--add_eigs_per_blk", type=int, default=3)
    ap.add_argument("--max_rank1", type=int, default=2500)
    ap.add_argument("--add_r1_per_blk", type=int, default=45)
    ap.add_argument("--eig_tol", type=float, default=1e-9)
    ap.add_argument("--seed_eigs_from_y", type=int, default=1)
    ap.add_argument("--freeze_r1_after_rd", type=int, default=999,
                    help="Stop injecting new r1 vectors after round N (keep U_b rotating to close all cuts!)")
    ap.add_argument("--freeze_U_after_rd", type=int, default=999,
                    help="Stop rotating U_b after round N so cutting planes converge to exact viol=0!")
    ap.add_argument("--max_cuts", type=int, default=600)
    ap.add_argument("--csdp_threads", type=int, default=16)
    ap.add_argument("--trace_reg_schedule", type=str, default="3e-7,1e-7,3e-8,1e-8,3e-9,0")
    ap.add_argument("--extra_W", type=str, default="")
    ap.add_argument("--replace_W", type=str, default="",
                    help="Replace warm_start W with compact Cauchy-Schwarz shielded W (.npz with W and optional diag_cover)!")
    ap.add_argument("--out_dir", type=str, required=True)
    args = ap.parse_args()
    reg_sched = [float(x) for x in args.trace_reg_schedule.split(",")]

    os.makedirs(args.out_dir, exist_ok=True)
    with open(os.path.join(args.out_dir, "param.csdp"), "w") as f:
        f.write("axtol=3.0e-8\natytol=3.0e-8\nobjtol=3.0e-8\npinftol=1.0e8\ndinftol=1.0e8\n"
                "maxiter=100\nminstepfrac=0.90\nmaxstepfrac=0.97\nminstepp=1.0e-8\nminstepd=1.0e-8\n"
                "usexzgap=1\ntweakgap=0\naffine=0\nprintlevel=1\nperturbobj=0\nfastmode=0\n")

    T0 = time.time()
    lib, N6, N7, NF15, dims = load_lib(20)
    litmus = load_litmus()
    del6_0 = load_del6_first(N7)
    litmus_union = set(int(h) for _, hs, _ in litmus for h in hs)

    active_blocks = list(range(32)) + ([32, 33, 34, 35] if args.use_var2 else [])

    def max_r_for(b):
        if b < 7 or b >= 32: return min(dims[b], args.max_r_small)
        if b in (7, 8): return min(dims[b], args.max_r_s3)
        return min(dims[b], args.max_r_s5)

    ws = np.load(args.warm_start, allow_pickle=True)
    protected_W = set(litmus_union)
    if args.replace_W and os.path.exists(args.replace_W):
        rw = np.load(args.replace_W, allow_pickle=True)
        W_set = set(int(h) for h in rw["W"]) | litmus_union
        if "diag_cover" in rw:
            for h in rw["diag_cover"]: protected_W.add(int(h))
    else:
        W_set = set(int(h) for h in ws["W"]) | litmus_union
    if args.extra_W and os.path.exists(args.extra_W):
        ew = np.load(args.extra_W, allow_pickle=True)
        for h in ew["W"]: W_set.add(int(h))
    W = np.array(sorted(W_set), dtype=np.int32)
    in_W = np.zeros(N7, dtype=bool); in_W[W] = True

    U_list = [np.zeros((dims[b], 0), dtype=np.float64) for b in range(36)]
    r1_bank = []  # list of (b, unit_vec_float64)

    for b in active_blocks:
        mr = max_r_for(b)
        if f"U_{b}" in ws and ws[f"U_{b}"].size > 0 and f"F_{b}" in ws and ws[f"F_{b}"].size > 0:
            # Put top mr eigenvectors of Q_b = F_b^T F_b into U_list[b], and tail eigenvectors into r1_bank!
            F = ws[f"F_{b}"]
            Q = F.T @ F
            ev, ec = np.linalg.eigh(Q)
            keep = np.flatnonzero(ev > 1e-11 * max(1e-12, float(ev[-1])))[::-1]
            if keep.size > 0:
                vecs_desc = ec[:, keep].T # (k, d) descending eigenvalue!
                U_list[b] = np.ascontiguousarray(vecs_desc[:mr].T, dtype=np.float64)
                for row in vecs_desc[mr:]:
                    r1_bank.append((b, np.ascontiguousarray(row, dtype=np.float64)))
        else:
            cands = []
            if f"F_{b}" in ws and ws[f"F_{b}"].size > 0:
                cands.append(ws[f"F_{b}"])
            elif f"U_{b}" in ws and ws[f"U_{b}"].size > 0:
                cands.append(ws[f"U_{b}"].T)
            elif f"V_{b}" in ws and ws[f"V_{b}"].size > 0:
                cands.append(ws[f"V_{b}"][:mr])
            elif dims[b] <= 11:
                cands.append(np.eye(dims[b]))
            if cands:
                U_list[b] = qr_orthonormalize(cands, dims[b], mr)
    if len(r1_bank) > args.max_rank1:
        r1_bank = r1_bank[:args.max_rank1]

    M_mats = [np.zeros((dims[b], dims[b]), dtype=np.float64) for b in range(36)]
    M_ptrs = (ctypes.POINTER(ctypes.c_double) * 36)()
    for b in active_blocks: M_ptrs[b] = M_mats[b].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    cG_all = np.zeros(N7, dtype=np.float64)
    cG_lit59 = np.zeros(N7, dtype=np.float64)
    pool = ThreadPoolExecutor(max_workers=16)

    # Pre-seed r1_bank from warm_start's primal y (immediately captures ALL ~1,000 missing tail eigs on RD 1!)
    if args.seed_eigs_from_y and args.max_rank1 > 0 and "y" in ws and "W" in ws:
        W_ws = np.ascontiguousarray(ws["W"], dtype=np.int32)
        y_ws = np.ascontiguousarray(np.maximum(0.0, ws["y"]), dtype=np.float64)
        if y_ws.sum() > 0:
            y_ws /= y_ws.sum()
            nz = np.flatnonzero(y_ws > 1e-13)
            lib.k4_build_M_all(W_ws[nz].ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                               y_ws[nz].ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                               len(nz), args.rho_hi, M_ptrs)
            def seed_eig(b):
                ev, ec = np.linalg.eigh(M_mats[b])
                out = []
                # For empty blocks (like b=14,17,21), also put top 6 into U_list!
                cap = args.add_r1_per_blk if b not in (7, 8) else max(args.add_r1_per_blk, 80)
                for k in range(min(cap, len(ev))):
                    if ev[k] < -args.eig_tol:
                        v = np.ascontiguousarray(ec[:, k], dtype=np.float64)
                        out.append((float(ev[k]), b, v))
                    else:
                        break
                return b, out
            seeded = []
            for fut in [pool.submit(seed_eig, b) for b in active_blocks]:
                b, out = fut.result()
                if U_list[b].shape[1] == 0 and len(out) > 0:
                    take_u = min(len(out), min(8, max_r_for(b)))
                    U_list[b] = qr_orthonormalize([np.vstack([x[2] for x in out[:take_u]])], dims[b], max_r_for(b))
                    out = out[take_u:]
                seeded.extend(out)
            # Sort by most negative eigenvalue first, cap total r1_bank at max_rank1!
            seeded.sort(key=lambda x: x[0])
            room = max(0, args.max_rank1 - len(r1_bank))
            for evk, b, v in seeded[:room]:
                r1_bank.append((b, v))
            print(f"[SEED-EIGS] Retained tail r1 + injected {min(len(seeded), room)} neg eigs -> r1_bank={len(r1_bank)} (worst={seeded[0][0] if seeded else 0.0:+.2e})!", flush=True)

    print(f"[HYBRID-SDP-CG] Seed W={len(W)} | sum(r_b)={sum(u.shape[1] for u in U_list)} "
          f"| sum(r(r+1)/2)={sum(u.shape[1]*(u.shape[1]+1)//2 for u in U_list)} | rank1_bank={len(r1_bank)} "
          f"| rho=[{args.rho_lo:.10f}, {args.rho_hi:.10f}]", flush=True)

    U_best = 1e9

    for rd in range(1, args.rounds + 1):
        in_bin = os.path.join(args.out_dir, f"rd{rd}_in.bin")
        dat_s  = os.path.join(args.out_dir, f"rd{rd}.dat-s")
        meta_f = os.path.join(args.out_dir, f"rd{rd}_meta.txt")
        sol_f  = os.path.join(args.out_dir, f"rd{rd}.sol")

        # 1. Write subspace_in.bin (with optional rank-1 eigenvector bank!)
        with open(in_bin, "wb") as f:
            f.write(struct.pack("<iiiiidd", len(W), args.use_S, args.use_ds4, args.use_f15, args.use_zhi, args.rho_lo, args.rho_hi))
            f.write(W.tobytes())
            for b in range(36):
                r = U_list[b].shape[1]
                f.write(struct.pack("<ii", r, dims[b]))
                if r > 0:
                    f.write(np.ascontiguousarray(U_list[b], dtype=np.float64).tobytes())
            f.write(struct.pack("<i", len(r1_bank)))
            for bk, vk in r1_bank:
                f.write(struct.pack("<ii", bk, dims[bk]))
                f.write(np.ascontiguousarray(vk, dtype=np.float64).tobytes())

        treg = reg_sched[min(rd - 1, len(reg_sched) - 1)]
        subprocess.run([os.path.join(BIN_DIR, "write_subspace_sdp"), in_bin, dat_s, meta_f, f"{treg:.12g}"], check=True)

        # 2. Run BLAS3 OpenMP csdp_turbo (op_o sets OpenBLAS=1 inside tiles, restores csdp_threads for 16-core dpotrf_!)
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = str(args.csdp_threads)
        env["OPENBLAS_NUM_THREADS"] = str(args.csdp_threads)
        t_csdp0 = time.time()
        proc = subprocess.run(
            [CSDP_BIN, dat_s, sol_f],
            cwd=args.out_dir, env=env, capture_output=True, text=True
        )
        dt_csdp = time.time() - t_csdp0
        csdp_tail = [ln for ln in proc.stdout.splitlines() if ln.strip()][-6:]
        print(f"  [RD {rd} CSDP {dt_csdp:.1f}s rc={proc.returncode}] " + " | ".join(csdp_tail[-3:]), flush=True)

        # 3. Parse meta + CSDP .sol!
        meta = {}; blk_map = {}
        with open(meta_f) as f:
            for ln in f:
                ps = ln.strip().split()
                if not ps: continue
                if ps[0] == "blk":
                    blk_map[int(ps[1])] = (int(ps[2]), int(ps[3]))
                else:
                    meta[ps[0]] = int(ps[1])
        nblocks = meta["nblocks"]; diag_sz = meta["diag_sz"]
        R_mats = {b: np.zeros((r, r), dtype=np.float64) for _, (b, r) in blk_map.items()}
        diag_X = np.zeros(diag_sz + 1, dtype=np.float64)
        with open(sol_f) as f:
            y_line = f.readline().strip().split()
            y_csdp = np.array([float(x) for x in y_line[:len(W)]], dtype=np.float64)
            for ln in f:
                if not ln or ln[0] != "2": continue
                ps = ln.split()
                cb = int(ps[1]); i = int(ps[2]); j = int(ps[3]); val = float(ps[4])
                if cb == nblocks:
                    diag_X[i] = val
                else:
                    orig_b, _ = blk_map[cb]
                    R_mats[orig_b][i - 1, j - 1] = val
                    R_mats[orig_b][j - 1, i - 1] = val

        p_sol = np.maximum(0.0, -y_csdp)
        if p_sol.sum() > 0: p_sol /= p_sol.sum()
        B_alpha = float(diag_X[1])

        tau_S = float(diag_X[meta["idx_S"]] - diag_X[meta["idx_S"] + 1]) if meta["idx_S"] > 0 else 0.0
        tau4 = np.zeros(7, dtype=np.float64)
        if meta["idx_ds4"] > 0:
            i0 = meta["idx_ds4"]
            for f_i in range(6): tau4[f_i] = diag_X[i0 + f_i] - diag_X[i0 + 6 + f_i]
        z_lo = np.zeros(NF15, dtype=np.float64)
        z_hi = np.zeros(NF15, dtype=np.float64)
        if meta["idx_f15_lo"] > 0:
            i0 = meta["idx_f15_lo"]
            for f_i in range(NF15): z_lo[f_i] = max(0.0, diag_X[i0 + f_i])
        if meta["idx_f15_hi"] > 0:
            i0 = meta["idx_f15_hi"]
            for f_i in range(NF15): z_hi[f_i] = max(0.0, diag_X[i0 + f_i])
        w_deg5 = z_lo - z_hi
        w_flat5 = -args.rho_lo * z_lo + args.rho_hi * z_hi

        # Extract active rank-1 weights c_k >= 0!
        r1_c = np.zeros(len(r1_bank), dtype=np.float64)
        if meta.get("idx_r1", -1) > 0:
            i0 = meta["idx_r1"]
            for k in range(len(r1_bank)):
                r1_c[k] = max(0.0, diag_X[i0 + k])
        r1_by_blk = [[] for _ in range(36)]
        active_r1_next = []  # (weight, b, v)
        n_r1_active = 0
        for k, (bk, vk) in enumerate(r1_bank):
            ck = float(r1_c[k])
            if ck > 1e-12:
                r1_by_blk[bk].append((ck, vk))
                n_r1_active += 1
            if ck > 1e-10:
                active_r1_next.append((ck, bk, vk))

        # Lift Q_b = U_b R_b^+ U_b^T + sum_k c_k v_k v_k^T and exact factors F_b!
        Q_mats = [None] * 36
        Q_ptrs = (ctypes.POINTER(ctypes.c_double) * 36)()
        F_act = {}
        active_sub_vecs = [None] * 36
        tot_rank = 0; var2_rank = 0
        for b in active_blocks:
            f_parts = []
            if b in R_mats:
                R = 0.5 * (R_mats[b] + R_mats[b].T)
                ev, ec = np.linalg.eigh(R)
                keep = ev > 1e-10 * max(1.0, float(ev[-1]))
                if np.any(keep):
                    U_act = U_list[b] @ ec[:, keep]
                    f_parts.append(np.sqrt(ev[keep])[:, None] * U_act.T)
                keep_next = np.flatnonzero(ev > 1e-9 * max(1e-12, float(ev[-1])))[::-1]
                if keep_next.size > 0:
                    active_sub_vecs[b] = (U_list[b] @ ec[:, keep_next]).T
            if r1_by_blk[b]:
                f_r1 = np.vstack([np.sqrt(ck) * vk for ck, vk in r1_by_blk[b]])
                f_parts.append(f_r1)
            if not f_parts: continue
            F_b = np.vstack(f_parts)
            Q_b = np.ascontiguousarray(F_b.T @ F_b, dtype=np.float64)
            # Compress factors via eigh(Q_b) if rank exceeds dims[b] (keeps exact PSD & minimal factor count!)
            if F_b.shape[0] > dims[b]:
                evq, ecq = np.linalg.eigh(Q_b)
                kq = evq > 1e-11 * max(1.0, float(evq[-1]))
                F_b = np.ascontiguousarray(np.sqrt(evq[kq])[:, None] * ecq[:, kq].T, dtype=np.float64)
                Q_b = np.ascontiguousarray(F_b.T @ F_b, dtype=np.float64)
            Q_mats[b] = Q_b
            Q_ptrs[b] = Q_b.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
            F_act[b] = np.ascontiguousarray(F_b, dtype=np.float64)
            tot_rank += F_b.shape[0]
            if b >= 32: var2_rank += F_b.shape[0]

        # 4. FULL 1,295,600-MODEL SCAN! (~0.18s)
        lib.k4_eval_all_cG(
            Q_ptrs, tau_S,
            tau4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if args.use_ds4 else None,
            w_deg5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if args.use_f15 else None,
            w_flat5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if args.use_f15 else None,
            args.rho_hi,
            cG_all.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
        )
        U_glob = float(cG_all.max())
        max_W = float(cG_all[W].max())

        # Exact 5/9 Litmus audit (when rho_lo > 5/9, evaluate with rho_lo shifted to 5/9!)
        if args.rho_lo > 5.0/9.0 + 1e-12 and args.use_f15:
            w_flat5_59 = -(5.0/9.0) * z_lo + args.rho_hi * z_hi
            lib.k4_eval_all_cG(
                Q_ptrs, tau_S,
                tau4.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if args.use_ds4 else None,
                w_deg5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                w_flat5_59.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                args.rho_hi,
                cG_lit59.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
            )
            lit_min = min(float(np.dot(ps, cG_lit59[hs])) for _, hs, ps in litmus)
        else:
            lit_min = min(float(np.dot(ps, cG_all[hs])) for _, hs, ps in litmus)

        print(f"[RD {rd:2d} | {time.time()-T0:6.1f}s] B_csdp={B_alpha:.9f} | max_W={max_W:.9f} | U_GLOB={U_glob:.9f} "
              f"| lit59={lit_min:.7f} | |W|={len(W)} | tot_rank={tot_rank} (r1_act={n_r1_active}/{len(r1_bank)}, var2={var2_rank})", flush=True)
        assert lit_min >= 5.0/9.0 - 1e-5, f"LITMUS FAIL: {lit_min}"

        save_dict = {
            "U": U_glob, "B": B_alpha, "round": rd, "rho_lo": args.rho_lo, "rho_hi": args.rho_hi,
            "tau_S": tau_S, "tau4": tau4, "w_deg5": w_deg5, "w_flat5": w_flat5,
            "z_lo": z_lo, "z_hi": z_hi, "W": W, "y": p_sol,
        }
        for b, Fb in F_act.items(): save_dict[f"F_{b}"] = Fb
        for b in active_blocks:
            if U_list[b].shape[1] > 0: save_dict[f"U_{b}"] = U_list[b]
        np.savez(os.path.join(args.out_dir, "last_state.npz"), **save_dict)
        if U_glob < U_best - 1e-8:
            U_best = U_glob
            np.savez(os.path.join(args.out_dir, "best_cert.npz"), **save_dict)
            print(f"  >>> NEW GLOBAL BEST U_best = {U_best:.10f} SAVED! <<<", flush=True)

        for fp_rm in (in_bin, dat_s, sol_f):
            if os.path.exists(fp_rm): os.remove(fp_rm)

        if rd == args.rounds: break

        # 5. Compute M_b(p_sol) & extract FULL-SPECTRUM negative eigenvectors across ALL 36 blocks!
        nz_p = np.flatnonzero(p_sol > 1e-13)
        W_nz = np.ascontiguousarray(W[nz_p], dtype=np.int32)
        p_nz = np.ascontiguousarray(p_sol[nz_p], dtype=np.float64)
        lib.k4_build_M_all(W_nz.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                           p_nz.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                           len(W_nz), args.rho_hi, M_ptrs)

        def eig_b(b):
            ev, ec = np.linalg.eigh(M_mats[b])
            negs_u = []
            negs_r1 = []
            cap_r1 = args.add_r1_per_blk if b not in (7, 8) else max(args.add_r1_per_blk, 80)
            for k in range(min(args.add_eigs_per_blk + cap_r1, len(ev))):
                if ev[k] < -args.eig_tol:
                    v = np.ascontiguousarray(ec[:, k], dtype=np.float64)
                    if len(negs_u) < args.add_eigs_per_blk:
                        negs_u.append(v)
                    else:
                        negs_r1.append((float(ev[k]), b, v))
                else:
                    break
            sum_neg = float(ev[ev < -args.eig_tol].sum())
            return b, float(ev[0]), sum_neg, negs_u, negs_r1

        min_eig_all = 0.0
        sum_neg_all = 0.0
        n_added_u = 0
        new_r1_cands = []
        for fut in [pool.submit(eig_b, b) for b in active_blocks]:
            b, me, sn, negs_u, negs_r1 = fut.result()
            if me < min_eig_all: min_eig_all = me
            sum_neg_all += sn
            mr = max_r_for(b)
            # Promote largest active directions (from R_b and active_r1) + top negs_u into U_list[b]!
            cands = []
            n_neg_u = len(negs_u)
            if active_sub_vecs[b] is not None and active_sub_vecs[b].shape[0] > 0:
                keep_act = max(0, mr - n_neg_u)
                if keep_act > 0: cands.append(active_sub_vecs[b][:keep_act])
            elif U_list[b].shape[1] > 0:
                keep_act = max(0, mr - n_neg_u)
                if keep_act > 0: cands.append(U_list[b].T[:keep_act])
            if rd < args.freeze_U_after_rd:
                if negs_u:
                    cands.append(np.vstack(negs_u))
                    n_added_u += n_neg_u
                if cands:
                    U_list[b] = qr_orthonormalize(cands, dims[b], mr)
            new_r1_cands.extend(negs_r1)

        # Build next r1_bank: if rd < freeze_r1_after_rd, expand with new negative eigs; else FREEZE r1_bank so cuts close cleanly!
        if args.max_rank1 > 0:
            if rd < args.freeze_r1_after_rd:
                active_r1_next.sort(key=lambda x: -x[0])
                new_r1_cands.sort(key=lambda x: x[0])
                n_new_budget = min(len(new_r1_cands), max(args.max_rank1 - len(active_r1_next), int(0.25 * args.max_rank1)))
                n_old_keep = min(len(active_r1_next), args.max_rank1 - n_new_budget)
                r1_bank = [(bk, vk) for _, bk, vk in active_r1_next[:n_old_keep]]
                r1_bank.extend([(bk, vk) for _, bk, vk in new_r1_cands[:n_new_budget]])
            # else: keep r1_bank frozen while U_b continues rotating to absorb all remaining cuts!
        else:
            r1_bank = []

        # 6. Cutting planes: add violated models outside W!
        viol_idx = np.flatnonzero((cG_all > B_alpha + 1e-6) & (~in_W))
        n_cuts = 0
        if len(viol_idx) > 0:
            order = viol_idx[np.argsort(-cG_all[viol_idx])]
            if len(order) <= args.max_cuts:
                picked = [int(h) for h in order]
            else:
                picked = []; picked_set = set(); seen_h6 = {}
                for h in order:
                    h6 = int(del6_0[h]); c = seen_h6.get(h6, 0)
                    if c < 6:
                        hi = int(h); picked.append(hi); picked_set.add(hi); seen_h6[h6] = c + 1
                        if len(picked) >= args.max_cuts: break
                if len(picked) < args.max_cuts:
                    for h in order:
                        hi = int(h)
                        if hi not in picked_set:
                            picked.append(hi); picked_set.add(hi)
                            if len(picked) >= args.max_cuts: break
            new_W = np.array(sorted(picked), dtype=np.int32)
            W = np.concatenate([W, new_W]); in_W[new_W] = True
            n_cuts = len(new_W)
            if len(W) > 16000:
                keep_mask = np.array([(p_sol[i] > 1e-9 if i < len(p_sol) else True) or (B_alpha - cG_all[W[i]] < 3e-4) or (int(W[i]) in protected_W) for i in range(len(W))])
                if np.sum(keep_mask) >= 12000:
                    for i in range(len(W)):
                        if not keep_mask[i]: in_W[W[i]] = False
                    W = np.ascontiguousarray(W[keep_mask], dtype=np.int32)

        print(f"  [RD {rd:2d} UPDATE] minEig={min_eig_all:+.2e} sumNeg={sum_neg_all:+.2e} | +U={n_added_u} r1_bank={len(r1_bank)} "
              f"| +cuts={n_cuts} (viol={len(viol_idx)}) | next |W|={len(W)} | sum(r)={sum(u.shape[1] for u in U_list)}", flush=True)

        if U_glob - B_alpha <= 5e-7 and (min_eig_all >= -1e-8 or rd >= args.freeze_U_after_rd):
            print(f"[CONVERGED!!] U_best = {U_best:.10f}", flush=True)
            break

    pool.shutdown()
    print(f"[HYBRID-SDP-CG DONE] Best certified float U_best = {U_best:.10f} in {time.time()-T0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
