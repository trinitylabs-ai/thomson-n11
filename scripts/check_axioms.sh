#!/usr/bin/env bash
# Build the standalone Lean 4 package and audit all theorem axioms across two tiers:
#   1. [pure_kernel]: ONLY Lean's three standard axioms [propext, Classical.choice, Quot.sound]
#      (zero `sorryAx`, `ofReduceBool`, `trustCompiler`, `native_decide`, or custom axioms).
#   2. [stage1_native_decide]: standard axioms + Stage-1 `native_decide` leaf certificate checks
#      from `CapCeil` covering-radius windows `w7 .. w0` ONLY (zero `sorryAx`, zero custom axioms).
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/lean"

echo "=== Lean 4 Toolchain ==="
lean --version

echo "=== Fetching Mathlib cache (if needed) & building ThomsonN11 ==="
if [ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  lake exe cache get || true
fi
lake build ThomsonN11

echo "=== Auditing Axioms ([pure_kernel] + [stage1_native_decide]) ==="
TMP_AUDIT="$(mktemp "${TMPDIR:-/tmp}/thomson_n11_axiom_audit.XXXXXX.lean")"
TMP_OUT="$(mktemp "${TMPDIR:-/tmp}/thomson_n11_axiom_audit_out.XXXXXX.txt")"
trap 'rm -f "$TMP_AUDIT" "$TMP_OUT"' EXIT

cat > "$TMP_AUDIT" << 'EOF'
import GlobalAssemblyTriangulated

-- Tier 1: [pure_kernel] theorems & CapCeil soundness modules
#print axioms Thomson.Degree78.degree_le_six
#print axioms Thomson.DelaunayHandoff.Assembly.physicalCore_chart_registration
#print axioms Thomson.Cap55.w8_row
#print axioms Thomson.CapHigh.high_dot
#print axioms Thomson.DualCert.check_of_checkTR
#print axioms Thomson.Cap3.exists_active_perm
#print axioms Thomson.Cap3.momsem3
#print axioms Thomson.Cap3.bv3_psd
#print axioms Thomson.Cap3.pivB_psd
#print axioms Thomson.Cap3.pivO_psd
#print axioms Thomson.Cap3.forceB_nrm
#print axioms Thomson.Cap3.forceO_nrm
#print axioms Thomson.Cap3.balance_nrm
#print axioms Thomson.Cap3.dirichlet_nrm
#print axioms Thomson.Cap3.row_of_main3
#print axioms Thomson.Cap3.row_of_main3_stat

-- Tier 2: [stage1_native_decide] ceiling closure & global assembly theorems
#print axioms Thomson.CapCeil.physical_rows
#print axioms Thomson.DelaunayHandoff.Assembly.ExteriorReceipts.toExteriorInputs
#print axioms Thomson.DelaunayHandoff.Assembly.global_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.global_for_unique_root_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.global_unique_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.global_unique_for_unique_root_from_receipts
EOF

lake env lean "$TMP_AUDIT" > "$TMP_OUT" 2>&1

AUDIT_OUT_FILE="$TMP_OUT" python3 - << 'PY'
import os, pathlib, re, sys

out = pathlib.Path(os.environ["AUDIT_OUT_FILE"]).read_text(encoding="utf-8")
if "sorryAx" in out or "declaration uses 'sorry'" in out:
    print("ERROR: sorryAx / sorry detected in Lean output!", file=sys.stderr)
    sys.exit(1)

STD = {"propext", "Classical.choice", "Quot.sound"}
STAGE1_BUILTINS = {"Lean.ofReduceBool", "Lean.trustCompiler"}
STAGE1_NATIVE_RE = re.compile(r"^Thomson\.(Cap7|Cap3|CapW[0-6])\.[A-Za-z0-9_.]+\._native\.native_decide\.ax_\d+_\d+$")

PURE_THMS = [
    "Thomson.Degree78.degree_le_six",
    "Thomson.DelaunayHandoff.Assembly.physicalCore_chart_registration",
    "Thomson.Cap55.w8_row",
    "Thomson.CapHigh.high_dot",
    "Thomson.DualCert.check_of_checkTR",
    "Thomson.Cap3.exists_active_perm",
    "Thomson.Cap3.momsem3",
    "Thomson.Cap3.bv3_psd",
    "Thomson.Cap3.pivB_psd",
    "Thomson.Cap3.pivO_psd",
    "Thomson.Cap3.forceB_nrm",
    "Thomson.Cap3.forceO_nrm",
    "Thomson.Cap3.balance_nrm",
    "Thomson.Cap3.dirichlet_nrm",
    "Thomson.Cap3.row_of_main3",
    "Thomson.Cap3.row_of_main3_stat",
]

STAGE1_THMS = [
    "Thomson.CapCeil.physical_rows",
    "Thomson.DelaunayHandoff.Assembly.ExteriorReceipts.toExteriorInputs",
    "Thomson.DelaunayHandoff.Assembly.global_from_receipts",
    "Thomson.DelaunayHandoff.Assembly.global_for_unique_root_from_receipts",
    "Thomson.DelaunayHandoff.Assembly.global_unique_from_receipts",
    "Thomson.DelaunayHandoff.Assembly.global_unique_for_unique_root_from_receipts",
]

parsed = {}
for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out, re.S):
    thm = m.group(1).strip()
    axs = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
    parsed[thm] = axs

for thm in PURE_THMS:
    if thm not in parsed:
        print(f"ERROR: Missing #print axioms output for {thm}", file=sys.stderr)
        sys.exit(1)
    axs = parsed[thm]
    bad = [a for a in axs if a not in STD]
    if bad:
        print(f"ERROR: Non-standard axiom(s) in [pure_kernel] theorem {thm}: {bad}", file=sys.stderr)
        sys.exit(1)
    print(f"  [pure_kernel] {thm}: {axs}")

for thm in STAGE1_THMS:
    if thm not in parsed:
        print(f"ERROR: Missing #print axioms output for {thm}", file=sys.stderr)
        sys.exit(1)
    axs = parsed[thm]
    std_used = [a for a in axs if a in STD]
    native_used = [a for a in axs if a in STAGE1_BUILTINS or STAGE1_NATIVE_RE.match(a)]
    bad = [a for a in axs if a not in STD and a not in STAGE1_BUILTINS and not STAGE1_NATIVE_RE.match(a)]
    if bad:
        print(f"ERROR: Forbidden/custom axiom(s) in [stage1_native_decide] theorem {thm}: {bad[:10]}", file=sys.stderr)
        sys.exit(1)
    print(f"  [stage1_native_decide] {thm}: std={std_used} + {len(native_used)} CapCeil native_decide leaf checks (0 sorryAx, 0 custom axioms)")
PY

echo "=== [PASS] All Lean 4.29.1 theorems verified (0 sorryAx, 0 custom axioms) ==="
