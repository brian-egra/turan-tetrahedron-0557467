#!/usr/bin/env bash
set -euo pipefail

# Standalone Lean 4 verification & axiom audit script (zero Mathlib, zero external deps).
# Usage: ./verify_lean.sh [path/to/lean]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_BIN="${1:-${LEAN:-lean}}"

if ! command -v "$LEAN_BIN" >/dev/null 2>&1; then
  echo "ERROR: Lean binary not found: $LEAN_BIN" >&2
  exit 1
fi

LEAN_VER="$("$LEAN_BIN" --version)"
echo "Using Lean: $LEAN_VER"

TARGET="$SCRIPT_DIR/TuranTetrahedron2026.lean"
echo "------------------------------------------------------------------------"
echo "1. Checking forbidden tokens (sorry/admit/native_decide/axiom) ..."
python3 - "$TARGET" <<'PY'
import re, sys, pathlib
txt = pathlib.Path(sys.argv[1]).read_text()
out, i, n, depth = [], 0, len(txt), 0
while i < n:
    if depth == 0 and txt[i:i+2] == '--':
        while i < n and txt[i] != '\n':
            i += 1
    elif txt[i:i+2] == '/-':
        depth += 1
        i += 2
    elif depth > 0 and txt[i:i+2] == '-/':
        depth -= 1
        i += 2
    elif depth == 0:
        out.append(txt[i])
        i += 1
    else:
        i += 1
code = "".join(out)
bad = re.findall(r'\b(sorry|admit|native_decide|axiom)\b', code)
if bad:
    print(f"ERROR: Forbidden code token(s) in {sys.argv[1]}: {bad}", file=sys.stderr)
    sys.exit(1)
thms = re.findall(r'^theorem\s+(T\w+)', code, re.M)
print(f"   Found {len(thms)} public theorems, 0 forbidden tokens.")
if len(thms) != 32:
    raise SystemExit(f"ERROR: Expected 32 public theorems, found {len(thms)}")
PY

echo "2. Compiling TuranTetrahedron2026.lean (zero warnings, zero stdout) ..."
t0=$(date +%s)
rc=0
out="$("$LEAN_BIN" -j 2 "$TARGET" 2>&1)" || rc=$?
t1=$(date +%s)
if [ "$rc" -ne 0 ] || [ -n "$out" ]; then
  echo "$out"
  echo "ERROR: Compilation failed or produced warnings/output (exit $rc)" >&2
  exit 1
fi
echo "   PASS: TuranTetrahedron2026.lean (exit=0, 0 warnings, $((t1 - t0))s)"

echo "3. Auditing #print axioms for all 32 public theorems ..."
TMP_AUDIT="$(mktemp "${TMPDIR:-/tmp}/turan_axiom_audit.XXXXXX.lean")"
trap 'rm -f "$TMP_AUDIT"' EXIT
cp "$TARGET" "$TMP_AUDIT"
python3 - "$TARGET" >> "$TMP_AUDIT" <<'PY'
import re, sys, pathlib
txt = pathlib.Path(sys.argv[1]).read_text()
thms = re.findall(r'^theorem\s+(T\w+)', txt, re.M)
print("\n-- Automated axiom audit")
for t in thms:
    print(f"#print axioms TuranTetrahedron2026.{t}")
PY

ax_out="$("$LEAN_BIN" -j 2 "$TMP_AUDIT" 2>&1)"
echo "$ax_out"
python3 - "$ax_out" <<'PY'
import re, sys
lines = [l.strip() for l in sys.argv[1].splitlines() if l.strip()]
allowed = {"propext", "Quot.sound"}
zero_ax = 0
for line in lines:
    if "does not depend on any axioms" in line:
        zero_ax += 1
    elif "depends on axioms:" in line:
        m = re.search(r'\[([^\]]*)\]', line)
        if not m:
            raise SystemExit(f"ERROR: Unexpected axiom line: {line}")
        axs = {a.strip() for a in m.group(1).split(',') if a.strip()}
        extra = axs - allowed
        if extra:
            raise SystemExit(f"ERROR: Disallowed axiom(s) {extra} in: {line}")
    else:
        raise SystemExit(f"ERROR: Unexpected output during axiom audit: {line}")
if len(lines) != 32:
    raise SystemExit(f"ERROR: Expected 32 axiom audit lines, got {len(lines)}")
print(f"   PASS: All 32 theorems audited ({zero_ax}/32 zero-axiom; rest subset of {{propext, Quot.sound}}; ZERO Classical.choice/sorryAx/native_decide).")
PY

echo "========================================================================"
echo "ALL 32 STANDALONE LEAN THEOREMS VERIFIED ($LEAN_VER; EXIT=0, 0 WARNINGS)."
