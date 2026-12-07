#!/usr/bin/env bash
# Build the standalone Lean 4 package and verify that the top-level N=11 global
# assembly theorems depend ONLY on Lean's three standard axioms:
#   [propext, Classical.choice, Quot.sound]
# with zero `sorryAx`, `ofReduceBool`, `trustCompiler`, or user-defined axioms.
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

echo "=== Auditing Kernel Axioms of GlobalAssemblyTriangulated ==="
OUT="$(lake env lean src/GlobalAssemblyTriangulated.lean 2>&1)"
echo "$OUT"

if echo "$OUT" | grep -E "sorryAx|declaration uses 'sorry'|ofReduceBool|trustCompiler"; then
  echo "ERROR: Forbidden axiom or sorry detected!"
  exit 1
fi

for thm in \
  "Thomson.DelaunayHandoff.Assembly.ExteriorReceipts.toExteriorInputs" \
  "Thomson.DelaunayHandoff.Assembly.global_from_receipts" \
  "Thomson.DelaunayHandoff.Assembly.global_for_unique_root_from_receipts" \
  "Thomson.DelaunayHandoff.Assembly.physicalCore_chart_registration" \
  "Thomson.DelaunayHandoff.Assembly.global_unique_from_receipts" \
  "Thomson.DelaunayHandoff.Assembly.global_unique_for_unique_root_from_receipts"; do
  LINE="$(echo "$OUT" | grep "'$thm' depends on axioms:" || true)"
  if [ -z "$LINE" ]; then
    echo "ERROR: Missing #print axioms output for $thm"
    exit 1
  fi
  CLEAN="$(echo "$LINE" | sed "s/.*depends on axioms: \[//; s/\]//; s/,//g")"
  for ax in $CLEAN; do
    case "$ax" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "ERROR: Non-standard axiom '$ax' in $thm!"; exit 1 ;;
    esac
  done
done

echo "=== [PASS] All Lean 4 kernel theorems verified with standard axioms only ==="
