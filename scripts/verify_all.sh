#!/usr/bin/env bash
# End-to-end verification of the N=11 Thomson Global Optimality & Uniqueness Proof:
#   1. Stream-fetch & SHA-256-verify exact certificate archive (if not already unpacked)
#   2. Run Pure-Rust structural, partition, Q=2^72 tree, grid & SHA-256 verifier (Layer 2)
#   3. Build Lean 4.29.1 formalization & audit standard kernel axioms (Layer 1)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DATA_SIDE="${1:-$ROOT/data/side_experiments}"

if [ ! -d "$DATA_SIDE" ]; then
  bash "$ROOT/scripts/fetch_certificates.sh"
fi

echo "=================================================================="
echo " Step 1/2: Pure-Rust Structural, Partition, Q=2^72 Tree & SHA Verifier"
echo "=================================================================="
cargo run --release --manifest-path "$ROOT/rust-verifier/Cargo.toml" -- all "$DATA_SIDE"

echo ""
echo "=================================================================="
echo " Step 2/2: Lean 4.29.1 Kernel Build & Standard-Axiom Audit"
echo "=================================================================="
bash "$ROOT/scripts/check_axioms.sh"

echo ""
echo "ALL END-TO-END VERIFICATION CHECKS PASSED."
