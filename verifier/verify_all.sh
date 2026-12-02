#!/usr/bin/env bash
set -euo pipefail

# End-to-end exact rational verification of ALL 4 STEPS:
#   - Step 0: pure-Python arbitrary-precision int verification over all 964 n=6 models
#             (uses the C++-generated k4_n6_lab.bin table from lab_n6.cpp and bundled
#             certs/step0_exact.bin.xz; zero third-party Python deps required!)
#   - Steps 1-3: zero-float __int128 C++ verification over all 1,295,600 n=7 models
#             (certify_k4_n7_exact.cpp also prints an auxiliary FP litmus check; the exact
#             zero-float 256-bit integer litmus decision lives in hostile_audit_n7.cpp)
#   - Independent pure-S_7 (5,040-perm, zero-index-table) hostile audit on Steps 1-3 with
#     unconditional (-DNDEBUG-safe) bit-for-bit cross-evaluator checks on sampled models,
#     exact 256-bit integer density-5/9 litmus checks (zero floats/tolerances), and exhaustive
#     race-free 31,588,352-extension catalog completeness verification!
#
# Usage:
#   ./verify_all.sh [--skip-completeness]
# Environment:
#   TURAN_DATA_DIR  Directory for generated catalog tables (default: ./data)
#   OMP_NUM_THREADS OpenMP thread count (default: all available cores)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

SKIP_COMP=0
if [ "${1:-}" = "--skip-completeness" ]; then
  SKIP_COMP=1
fi

export TURAN_DATA_DIR="${TURAN_DATA_DIR:-$SCRIPT_DIR/data}"
mkdir -p "$TURAN_DATA_DIR"

echo "=== 1. Building C++ exact verifiers and catalog generators ==="
make verifiers

if [ ! -f "$TURAN_DATA_DIR/k4_n6_lab.bin" ]; then
  echo "=== 2a. Enumerating all 964 K_4^(3)-free 6-vertex models ==="
  ./build/lab_n6
fi

if [ ! -f "$TURAN_DATA_DIR/k4_n7_tables.bin" ]; then
  echo "=== 2b. Enumerating all 1,295,600 K_4^(3)-free 7-vertex models & tables ==="
  ./build/build_n7_catalog
fi

if [ ! -f "$TURAN_DATA_DIR/litmus_n7_dists.bin" ]; then
  echo "=== 2c. Projecting 6 density-5/9 constructions for auxiliary litmus check ==="
  ./build/audit_n7_litmus
fi

TMP_CERTS="$(mktemp -d "${TMPDIR:-/tmp}/turan_certs.XXXXXX")"
trap 'rm -rf "$TMP_CERTS"' EXIT

echo "=== 3. Step 0: Deterministic pure-Python int verification over ALL 964 n=6 models ==="
python3 src/certify_n6_step0.py --verify certs/step0_exact.bin.xz --out-json "$TMP_CERTS/step0_out.json"
python3 - step0_n6_exact_cert.json "$TMP_CERTS/step0_out.json" <<'PY'
import json, sys
ref = json.load(open(sys.argv[1]))
got = json.load(open(sys.argv[2]))
for k in ["raw_num", "raw_den", "red_num", "red_den", "strict_upper", "N6", "ranks", "S_scale"]:
    if ref[k] != got[k]:
        raise SystemExit(f"ERROR: Step 0 mismatch on {k}: expected {ref[k]}, got {got[k]}")
print(f"   EXACT MATCH with {sys.argv[1]}: {got['red_num']}/{got['red_den']}")
PY

echo "=== 4. Decompressing Steps 1-3 exact integer certificates ==="
for step in step1 step2 step3; do
  xz -dc "certs/${step}_exact.bin.xz" > "$TMP_CERTS/${step}_exact.bin"
done

echo "=== 5. Running zero-float __int128 exact certifier over ALL 1,295,600 models ==="
for step in step1 step2 step3; do
  echo "--- Verifying ${step}_exact.bin ---"
  ./build/certify_k4_n7_exact "$TMP_CERTS/${step}_exact.bin" "$TMP_CERTS/${step}_out.json" "$TMP_CERTS/${step}_fast_lhs.bin"
  python3 - "${step}_exact_cert.json" "$TMP_CERTS/${step}_out.json" <<'PY'
import json, sys
ref = json.load(open(sys.argv[1]))
got = json.load(open(sys.argv[2]))
for k in ["raw_num", "raw_den", "red_num", "red_den", "argmax_h", "argmax_mask", "tot_factors", "M_scale", "rho_lo", "rho_hi"]:
    if ref[k] != got[k]:
        raise SystemExit(f"ERROR: Mismatch on {k}: expected {ref[k]}, got {got[k]}")
print(f"   EXACT MATCH with {sys.argv[1]}: {got['red_num']}/{got['red_den']}")
PY
done

echo "=== 6. Independent pure-S_7 hostile audit (Steps 1-3) + bit-for-bit cross-check + exact-int litmus ==="
./build/hostile_audit_n7 "$TMP_CERTS/step1_exact.bin" 1 --fast-dump "$TMP_CERTS/step1_fast_lhs.bin" 0 | tee "$TMP_CERTS/audit_step1.log"
./build/hostile_audit_n7 "$TMP_CERTS/step2_exact.bin" 1 --fast-dump "$TMP_CERTS/step2_fast_lhs.bin" 0 | tee "$TMP_CERTS/audit_step2.log"
./build/hostile_audit_n7 "$TMP_CERTS/step3_exact.bin" "$SKIP_COMP" --fast-dump "$TMP_CERTS/step3_fast_lhs.bin" 1295599 0 | tee "$TMP_CERTS/audit_step3.log"

SUMMARY_LINE="$(python3 - "$TMP_CERTS" "$SKIP_COMP" <<'PY'
import pathlib, re, sys
d = pathlib.Path(sys.argv[1])
skip_comp = int(sys.argv[2])
total_xchk = 0
total_lit = 0
for s in ("step1", "step2", "step3"):
    txt = (d / f"audit_{s}.log").read_text()
    m = re.search(r'\[CROSS-CHECK PASSED\].*ALL (\d+)/(\d+) sampled models \(0 mismatches\)', txt)
    if not m or m.group(1) != m.group(2) or int(m.group(1)) <= 0:
        sys.exit(f"ERROR: Missing or failed cross-check confirmation in {s}")
    total_xchk += int(m.group(1))
    lits = re.findall(r'\[BF-S7 EXACT-INT LITMUS 5/9\].*>= 5/9 EXACTLY!', txt)
    if len(lits) != 6:
        sys.exit(f"ERROR: Expected 6 exact-int litmus passes in {s}, found {len(lits)}")
    total_lit += len(lits)
if not skip_comp:
    txt3 = (d / "audit_step3.log").read_text()
    if "AUDIT A2 PASSED: 31,588,352 extensions -> 0 missing, 0 unhit" not in txt3:
        sys.exit("ERROR: Missing AUDIT A2 completeness confirmation in step3")
comp_str = "completeness skipped" if skip_comp else "31,588,352-ext completeness passed"
print(f"VERIFIED: Step 0 (964 models) + Steps 1-3 (1,295,600 models each) + {total_xchk}/{total_xchk} cross-checks + {total_lit}/{total_lit} exact-int litmus ({comp_str}).")
PY
)"

echo "========================================================================"
echo "$SUMMARY_LINE"
