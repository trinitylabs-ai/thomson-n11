# Reproducing Verification & Repository Structure

## 1. Prerequisites

* **Rust** (`>= 1.80`, via `rustup`) — for Layer 2 ([`rust-verifier/`](../rust-verifier/))
* **Lean 4** (`leanprover/lean4:v4.29.1`, via [`elan`](https://github.com/leanprover/elan)) — for Layer 1 ([`lean/`](../lean/))
* `curl`, `tar`, `shasum` (or `sha256sum`)
* *(Optional, for Layer 3 sample dual replay)*: Python 3.10+ with `numpy`, `scipy`, `clarabel` (top-level import only), and `c++` (C++17)

## 2. End-to-End Layer 1 + Layer 2 Verification

```bash
git clone https://github.com/trinitylabs-ai/thomson-n11.git
cd thomson-n11
./scripts/verify_all.sh
```

[`scripts/verify_all.sh`](../scripts/verify_all.sh) automatically:
1. Downloads, SHA-256-verifies, and stream-extracts the single-file certificate bundle (`thomson-n11-certificates-v1.1.tar.gz`, `1,221.13 MiB` / ~`1.19 GiB` compressed, `1,613.53 MiB` / ~`1.58 GiB` extracted across `12,962` SHA-256-pinned files) from GitHub Releases into `data/` (automatically deleting `data/` and failing if any SHA-256 check fails),
2. Runs the Pure-Rust structural/tree/hash verifier across `degree`, `caps`, `ceilings`, all 8 `Root` bands (including all 8,192 exterior half-cells), and all 44 Delaunay graphs (`cargo run --release`),
3. Builds the `ThomsonN11` Lean 4 package (`lake build`; the `Deg78/` degree-bound modules alone took about 4.3 CPU-hours, one module at a time, on the 8-core development laptop) and audits `#print axioms` ([`scripts/check_axioms.sh`](../scripts/check_axioms.sh)).

## 3. Re-Running Layer 3 Six-Sample Cold Dual Replay

With `data/` unpacked, run the committed standalone driver [`scripts/replay_samples.py`](../scripts/replay_samples.py) to cold-recompute any or all of the six verified sample certificates (`g724-plain`, `g724-lin`, `gx-g725`, `g726`, `g426`, `band2`, or `all`) from their `.npz` dual witnesses and assert bit-for-bit equality against the archived receipts (recorded in [`ledgers/SAMPLE_REPLAY_VERIFICATION.json`](../ledgers/SAMPLE_REPLAY_VERIFICATION.json)):

```bash
# Recompute all 6 sample families (G724 plain, G724 --lin, GX G725, G726, G426, and Root Band 2 Bp0..Bp4):
python3 -B scripts/replay_samples.py --sample all

# Or run only the Root Band 2 ([0.22, 0.24] pure_22_24, 5 Bernstein controls) replay:
python3 -B scripts/replay_samples.py --sample band2
```

## 4. Repository Structure

```text
thomson-n11/
├── lean/                   # Layer 1: Standalone Lean 4.29.1 package (Mathlib pinned)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── lean-toolchain
│   └── src/
│       ├── GlobalAssemblyTriangulated.lean   # Global optimality + O(3)×S₁₁ uniqueness & #print axioms
│       ├── RootUnique.lean                   # Core 10⁻¹⁸ root uniqueness & global assembly
│       ├── census_bridge/triangulation/      # Track A (1,249 catalog) & Track B (3D hull Euler)
│       └── Deg78/                            # Maximal degree ≤ 6: degrees 9/10 (angles), 8/7 (exact star certificates)
├── rust-verifier/          # Layer 2: Pure-Rust structural, partition, Q=2^72 tree & SHA-256 verifier
│   ├── Cargo.toml
│   └── src/
│       ├── main.rs
│       ├── rational.rs     # Exact BigRational, IEEE-754 f64 conversion, rigorous trig/sqrt
│       ├── angle_boxes.rs  # Bit-exact Q = 2^72 spherical dot propagation & automorphisms
│       ├── degree.rs       # Stage 1: degrees 9/10 geometry, 193^3 grids & CSC dropped-row debits
│       ├── caps_ceilings.rs# Stage 1: 14 pair-cap & 9 covering-radius window seams
│       ├── root_bands.rs   # Stage 2A: 8 Root bands [10^-4, 0.74] seams + 8,192 exterior slots
│       └── graphs_all.rs   # Stage 2B: 44-graph census, SHA chains & Q = 2^72 G724/G725/G1155 tree replay
├── docs/                   # Proof overview, reproduction guide, and G724 symmetry notes
├── ledgers/                # SHA-256 manifests & sanitized 6-sample dual-replay comparison ledger
├── scripts/                # verify_all.sh, check_axioms.sh, fetch_certificates.sh, replay_samples.py
├── PROOF_ARCHITECTURE.md   # Three-layer verification boundary & 1-to-1 Lean premise specification
├── PROVENANCE.md           # Development timeline & mathematical literature references
└── LICENSE                 # MIT License
```
