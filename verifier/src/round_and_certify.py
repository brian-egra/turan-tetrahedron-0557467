#!/usr/bin/env python3
"""
Convert a floating-point best_cert.npz into an EXACT integer certificate cert_int.bin
(SVD factor reduction + rounding to integers / M_scale), then invoke certify_k4_n7_exact!
"""
import os, sys, struct, subprocess
BIN_DIR = os.environ.get('TURAN_BIN_DIR', './build')
import numpy as np

if len(sys.argv) < 7:
    print("Usage: round_and_certify.py <best_cert.npz> <p_lo> <q_lo> <p_hi> <q_hi> <M_scale> <out_bin> <out_json>")
    sys.exit(1)

npz_path = sys.argv[1]
p_lo, q_lo = int(sys.argv[2]), int(sys.argv[3])
p_hi, q_hi = int(sys.argv[4]), int(sys.argv[5])
M_scale = int(sys.argv[6])
out_bin = sys.argv[7]
out_json = sys.argv[8] if len(sys.argv) >= 9 else ""
M2 = M_scale * M_scale

d = np.load(npz_path)
dims = [2, 11, 64, 56, 50, 45, 7, 236, 191,
        1024, 896, 800, 720, 728, 784, 712, 652, 700, 640, 644, 594, 634, 584, 578, 545, 637, 580, 532, 526, 573, 527, 483,
        64, 56, 50, 45]
NF15 = 63

tau_S_int = int(round(float(d["tau_S"]) * M2)) if "tau_S" in d else 0
tau4_int = [int(round(float(x) * M2)) for x in d["tau4"]] if "tau4" in d else [0]*7
z_lo_int = [max(0, int(round(max(0.0, float(x)) * M2))) for x in d["z_lo"]] if "z_lo" in d else [0]*NF15
z_hi_int = [max(0, int(round(max(0.0, float(x)) * M2))) for x in d["z_hi"]] if "z_hi" in d else [0]*NF15

# SVD-compress each active block F_b and round each coordinate to integer / M_scale
blocks_int = []
tot_k = 0
for b in range(36):
    key = f"F_{b}"
    if key not in d or d[key].size == 0:
        blocks_int.append(np.zeros((0, dims[b]), dtype=np.int64))
        continue
    R = np.array(d[key], dtype=np.float64) # k x d
    # Compact SVD: R = U diag(S) Vt -> R^T R = Vt^T diag(S^2) Vt = sum_r (S_r v_r)(S_r v_r)^T
    _, S, Vt = np.linalg.svd(R, full_matrices=False)
    keep = S > 1e-9 * S[0]
    F_comp = (S[keep, None] * Vt[keep, :])
    F_int = np.round(F_comp * M_scale).astype(np.int64)
    # Drop all-zero rows
    nz = np.any(F_int != 0, axis=1)
    F_int = np.ascontiguousarray(F_int[nz], dtype=np.int64)
    blocks_int.append(F_int)
    tot_k += F_int.shape[0]

print(f"[ROUND] Float U={float(d['U']):.10f} | SVD-compressed total factors={tot_k} | M={M_scale} | "
      f"z_lo_act={sum(1 for x in z_lo_int if x>0)} z_hi_act={sum(1 for x in z_hi_int if x>0)}")

with open(out_bin, "wb") as f:
    f.write(struct.pack("<qqqqqq", M_scale, p_lo, q_lo, p_hi, q_hi, tau_S_int))
    f.write(struct.pack("<7q", *tau4_int))
    f.write(struct.pack(f"<{NF15}q", *z_lo_int))
    f.write(struct.pack(f"<{NF15}q", *z_hi_int))
    for b in range(36):
        F_int = blocks_int[b]
        f.write(struct.pack("<ii", F_int.shape[0], dims[b]))
        if F_int.shape[0] > 0:
            f.write(F_int.tobytes())

cmd = [os.path.join(BIN_DIR, "certify_k4_n7_exact"), out_bin]
if out_json: cmd.append(out_json)
subprocess.run(cmd, check=True)
