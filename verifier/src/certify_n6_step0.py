#!/usr/bin/env python3
"""
100% Zero-Float Exact Rational Step 0 Certifier on Plain n=6 K_4^(3)-free (964 models).
Proves pi(K_4^(3)) <= 4212493463587/7500000000000 < 5617/10000 with ZERO external
assumptions, ZERO Deg-Stat, ZERO Var2 — pure Razborov n=6 ordinary flag algebra SOS
in pure Python arbitrary-precision `int`!

Modes:
  1. Deterministic exact verification (default, ZERO third-party dependencies — Python stdlib only):
       python3 certify_n6_step0.py --verify certs/step0_exact.bin.xz [--out-json out.json]
  2. Fresh Clarabel SDP solve + exact Gram rounding (requires numpy, scipy, clarabel):
       python3 certify_n6_step0.py --solve [--out-cert certs/step0_exact.bin.xz] [--out-json out.json]
"""
import argparse
import json
import lzma
import os
import struct
import time
from fractions import Fraction

DATA_DIR = os.environ.get("TURAN_DATA_DIR", "./data")


def load_n6_tables(path):
    with open(path, "rb") as f:
        buf = f.read()
    off = 0

    def ri32():
        nonlocal off
        v = struct.unpack_from("<i", buf, off)[0]
        off += 4
        return v

    N6 = ri32()
    off += 8 * N6  # models6
    edge_cnt = list(struct.unpack_from(f"<{N6}i", buf, off))
    off += 4 * N6
    off += 4 * N6  # S_vec
    NF14 = ri32()
    off += 8 * NF14 * N6
    NT = ri32()
    ord_b = []
    for _ in range(NT):
        sl = ri32()
        nm = buf[off : off + sl].decode()
        off += sl
        nf = ri32()
        denom = ri32()
        nnz = ri32()
        ent = list(struct.iter_unpack("<iiii", buf[off : off + 16 * nnz]))
        off += 16 * nnz
        ord_b.append({"name": nm, "nf": nf, "denom": denom, "ent": ent})
    return N6, edge_cnt, ord_b


def verify_exact_factors(N6, edge_cnt, ord_b, S_scale, blocks):
    """Pure Python arbitrary-precision int verification: Q_b^{int} = L_b L_b^T >= 0."""
    if len(blocks) != len(ord_b):
        raise SystemExit(f"ERROR: Block count mismatch: {len(blocks)} vs {len(ord_b)}")
    S2 = S_scale * S_scale
    D = 720
    DENOM = D * S2
    lhs_int = [edge_cnt[h] * (D // 20) * S2 for h in range(N6)]
    ranks = []
    for ob, (nf, rk, rows) in zip(ord_b, blocks):
        if nf != ob["nf"]:
            raise SystemExit(f"ERROR: Dimension mismatch: {nf} vs {ob['nf']}")
        if ob["denom"] != D:
            raise SystemExit(f"ERROR: Unexpected denominator {ob['denom']}")
        ranks.append(rk)
        # Exact integer Gram matrix Q_int[i][j] = sum_r L[i][r] * L[j][r] (PSD by construction!)
        Q_int = [[0] * nf for _ in range(nf)]
        for i in range(nf):
            ri = rows[i]
            for j in range(i, nf):
                rj = rows[j]
                s = 0
                for a, b in zip(ri, rj):
                    s += a * b
                Q_int[i][j] = s
                Q_int[j][i] = s
        for h, i, j, cnt in ob["ent"]:
            lhs_int[h] += Q_int[i][j] * cnt

    max_lhs = max(lhs_int)
    argmax_h = lhs_int.index(max_lhs)
    frac = Fraction(max_lhs, DENOM)
    if not (frac < Fraction(5617, 10000)):
        raise SystemExit(f"ERROR: Expected < 5617/10000, got {float(frac)}")
    return max_lhs, DENOM, frac, argmax_h, ranks


def load_cert_bin(cert_path):
    raw = lzma.open(cert_path, "rb").read() if cert_path.endswith(".xz") else open(cert_path, "rb").read()
    off = 0
    S_scale, NT = struct.unpack_from("<qi", raw, off)
    off += 12
    blocks = []
    for _ in range(NT):
        nf, rk = struct.unpack_from("<ii", raw, off)
        off += 8
        vals = struct.unpack_from(f"<{nf * rk}q", raw, off)
        off += 8 * nf * rk
        rows = [vals[i * rk : (i + 1) * rk] for i in range(nf)]
        blocks.append((nf, rk, rows))
    if off != len(raw):
        raise SystemExit(f"ERROR: Trailing bytes in certificate: {len(raw) - off}")
    return S_scale, blocks


def solve_fresh_step0(N6, edge_cnt, ord_b, S_scale):
    import numpy as np
    import scipy.sparse as sp
    import clarabel

    A_list = [sp.csc_matrix(np.ones((1, N6))), -sp.eye(N6, format="csc")]
    b_list = [np.array([1.0]), np.zeros(N6)]
    cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(N6)]
    inv_s2 = 1.0 / np.sqrt(2.0)
    for ob in ord_b:
        nf = ob["nf"]
        inv_d = 1.0 / float(ob["denom"])
        rows, cols, vals = [], [], []
        for h, i, j, cnt in ob["ent"]:
            r = j * (j + 1) // 2 + i
            v = cnt * inv_d if i == j else cnt * inv_d * inv_s2
            rows.append(r)
            cols.append(h)
            vals.append(-v)
        Ab = sp.csc_matrix((vals, (rows, cols)), shape=(nf * (nf + 1) // 2, N6))
        A_list.append(Ab)
        b_list.append(np.zeros(Ab.shape[0]))
        cones.append(clarabel.PSDTriangleConeT(nf))

    A = sp.vstack(A_list, format="csc")
    b = np.concatenate(b_list)
    P = sp.csc_matrix((N6, N6))
    q = -(np.array(edge_cnt, dtype=np.float64) / 20.0)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    st.chordal_decomposition_enable = False
    sol = clarabel.DefaultSolver(P, q, A, b, cones, st).solve()
    print(f"[Step 0 n=6] Clarabel status={sol.status}, float bound={-sol.obj_val:.10f}")

    z = np.array(sol.z, dtype=np.float64)
    pos = 1 + N6
    blocks = []
    for ob in ord_b:
        nf = ob["nf"]
        dim = nf * (nf + 1) // 2
        zv = z[pos : pos + dim]
        pos += dim
        Q = np.zeros((nf, nf), dtype=np.float64)
        idx = 0
        for j in range(nf):
            for i in range(j + 1):
                val = zv[idx] if i == j else zv[idx] * inv_s2
                Q[i, j] = val
                Q[j, i] = val
                idx += 1
        ev, ec = np.linalg.eigh(Q)
        keep = ev > 1e-12
        F = ec[:, keep] * np.sqrt(ev[keep])
        L = np.round(F * S_scale).astype(np.int64)
        rows = [tuple(int(x) for x in L[i]) for i in range(nf)]
        blocks.append((nf, int(L.shape[1]), rows))
    return blocks


def save_cert_bin(out_path, S_scale, blocks):
    raw = bytearray(struct.pack("<qi", S_scale, len(blocks)))
    for nf, rk, rows in blocks:
        raw.extend(struct.pack("<ii", nf, rk))
        for r in rows:
            raw.extend(struct.pack(f"<{rk}q", *r))
    if out_path.endswith(".xz"):
        with open(out_path, "wb") as f:
            f.write(lzma.compress(bytes(raw)))
    else:
        with open(out_path, "wb") as f:
            f.write(bytes(raw))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", type=str, default="", help="Verify bundled exact integer Gram factor file (.bin or .bin.xz)")
    ap.add_argument("--solve", action="store_true", help="Re-solve plain n=6 SDP via Clarabel and round")
    ap.add_argument("--scale", type=int, default=10**6, help="Rounding scale S_scale for --solve mode")
    ap.add_argument("--out-cert", type=str, default="", help="Optional output path for rounded Gram factor binary")
    ap.add_argument("--out-json", type=str, default="", help="Optional output JSON summary path")
    args = ap.parse_args()

    t0 = time.time()
    N6, edge_cnt, ord_b = load_n6_tables(os.path.join(DATA_DIR, "k4_n6_lab.bin"))
    if N6 != 964:
        raise SystemExit(f"ERROR: Expected 964 n=6 models, found {N6}")

    if args.solve:
        S_scale = args.scale
        blocks = solve_fresh_step0(N6, edge_cnt, ord_b, S_scale)
        if args.out_cert:
            save_cert_bin(args.out_cert, S_scale, blocks)
    else:
        cert_path = args.verify or os.path.join(os.path.dirname(os.path.dirname(__file__)), "certs", "step0_exact.bin.xz")
        S_scale, blocks = load_cert_bin(cert_path)

    max_lhs, DENOM, frac, argmax_h, ranks = verify_exact_factors(N6, edge_cnt, ord_b, S_scale, blocks)
    dt = time.time() - t0
    print(f"[STEP 0 EXACT RATIONAL CERTIFIED!] pi(K_4^(3)) <= {frac.numerator}/{frac.denominator} = {float(frac):.12f} < 5617/10000!")
    print(f"  raw={max_lhs}/{DENOM}, ranks={ranks}, argmax_h={argmax_h}, S_scale={S_scale} ({dt:.2f}s, pure Python int)")

    summary = {
        "raw_num": str(max_lhs),
        "raw_den": str(DENOM),
        "red_num": str(frac.numerator),
        "red_den": str(frac.denominator),
        "decimal": float(frac),
        "strict_upper": "5617/10000",
        "N6": N6,
        "ranks": ranks,
        "S_scale": S_scale,
    }
    if args.out_json:
        with open(args.out_json, "w") as f:
            json.dump(summary, f, indent=2)


if __name__ == "__main__":
    main()
