# Verified Global Optimality for the $N = 11$ Thomson Problem

[![Verify Proof](https://github.com/trinitylabs-ai/thomson-n11/actions/workflows/verify.yml/badge.svg)](https://github.com/trinitylabs-ai/thomson-n11/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.29.1-3b82f6.svg)](lean/lean-toolchain)
[![Verifier](https://img.shields.io/badge/Verifier-Rust%20%2B%20Exact%20Dual%20Replay-dea584.svg)](rust-verifier/)

A machine-checkable global optimality and uniqueness proof suite for the classical **11-electron Thomson problem** (minimizing pairwise Coulomb potential energy $\sum_{0 \le i < j < 11} \|p_i - p_j\|^{-1}$ over unit-sphere configurations $p \in (S^2)^{11}$), developed by **[Trinity Labs AI](https://github.com/trinitylabs-ai)**.

Proved in the **Lean 4.29.1 kernel** (`global_unique_from_receipts` and `global_unique_for_unique_root_from_receipts` in [`lean/src/GlobalAssemblyTriangulated.lean`](lean/src/GlobalAssemblyTriangulated.lean), conditional on the five external exact rational certificate bundles audited in this repository): every globally minimal 11-point configuration on $S^2$ is isometric—up to $O(3)$ orthogonal transformation (`ColumnsOrthonormal`, including reflections) and vertex relabeling ($S_{11}$)—to the unique isolated $C_{2v}$ edge-contracted icosahedral equilibrium $p^\star = \operatorname{configuration}(z^\star)$ with energy

$$E(p^\star) \le \frac{40\,596\,450\,508\,190\,606}{10^{15}} < U = \frac{40\,596\,450\,508\,190\,617}{10^{15}} = 40.596450508190617.$$

---

## Trinity Architecture

This repository implements a numerical-to-formal global optimization proof pipeline structured around Trinity's **Hypothesis ↔ Solve ↔ Verify** loop for scientific and engineering intelligence:

1. **Hypothesis (Structural Reduction):** Decompose the 22-dimensional configuration space $(S^2)^{11} / O(3)$ into a near-root geodesic shell hierarchy ($d \le 0.74$) and a combinatorially finite exterior census of supporting 3D convex-hull Delaunay triangulations ($d > 0.74$).
2. **Solve (Certificate Synthesis):** Combine semidefinite programming (SDP), optimization-based bound tightening (OBBT), Farkas infeasibility witnesses, and exact integer-grid ($Q = 2^{72}$) spherical dot-interval propagation.
3. **Verify (Three-Layer Audit):** Formalize the topological, geometric, uniqueness, and assembly theorems in the **Lean 4.29.1 kernel** (standard axioms only), audit interval/partition coverage, `Q = 2^{72}` tree replay, and SHA-256 receipt chains in a **standalone Pure-Rust `BigRational` verifier**, and bundle the **zero-solver Python (`Fraction`) + C++17 dual replay scripts** (spot-verified bit-for-bit across five representative `.npz` certificate families; see [`ledgers/SAMPLE_REPLAY_VERIFICATION.json`](ledgers/SAMPLE_REPLAY_VERIFICATION.json)).

---

## Proof Idea Summary

Any global minimizer $p \in (S^2)^{11}$ exists by compactness, is collision-free, satisfies first-order spherical stationarity ($\nabla_{S^2} E(p) = 0$), and satisfies $E(p) \le E(p^\star) < U$ ("competitive configuration"). Let

$$d(p, p^\star) = \min_{B \in O(3),\; \sigma \in S_{11}} \sqrt{\sum_{i=0}^{10} \arccos\!\bigl(\langle B p_{\sigma(i)}, p^\star_i \rangle\bigr)^2}$$

denote the quotient product-geodesic distance to the reference $C_{2v}$ configuration $p^\star$. The proof partitions all competitive configurations at the exact seam $d(p, p^\star) = \frac{37}{50} = 0.74$:

```mermaid
flowchart TD
    A["Competitive Configuration p on (S²)¹¹: Stationary ∧ E(p) ≤ U"] --> B{"Quotient Distance d(p, p*) ≤ 0.74?"}
    B -- "Yes: Physical Core" --> C["Core Basin (d ≤ 4.98999999999×10⁻⁴)<br/>Lean 4 Kernel Proof: Aligns to |z − center| ≤ 47/20000 Cube ⇒ Unique Global Minimizer p* up to O(3)×S₁₁"]
    B -- "Yes: Radial Annulus" --> D["8 Gapless Spherical Shell Bands [10⁻⁴, 0.74]<br/>early · noLocalizer · nearestCopy · annuli · registered · november · bridge · last (cone + 8,192 exterior cells)<br/>Exact Rational Certificates: E(p) ≥ U > E(p*) (Contradiction)"]
    B -- "No: Exterior Regime (d > 0.74)" --> E["Pair-Dot Cap Chain & Covering Radius Ceiling<br/>Stationary + E ≤ U ⇒ max⟨pᵢ,pⱼ⟩ < 0.5667263 ∧ R_cov < 51.50°"]
    E --> F["Track B (Lean 4 Kernel Theorem)<br/>R_cov < 90° ⇒ 0 ∈ int conv(p), Spherical Euler Triangulation (V=11, E=27, F=18)"]
    F --> G["Track A (Lean 4 Kernel Theorem)<br/>Inductive Vertex-Split Completeness ⇒ Isomorphic to 1 of 1,249 Canonical Graphs"]
    G --> H["Max-Degree ≤ 6 Pruning<br/>Exact Spherical Angle & Coulomb Bounds Eliminate Degrees 7, 8, 9, 10 ⇒ 44 Graphs Remain"]
    H --> I["44 Delaunay Graph Cells<br/>12 Pure-Geometry Exclusions + 32 Exact Q=2⁷² OBBT/SOS/Farkas Cascades ⇒ Contradiction"]
```

### 1. Near-Root Regime ($d(p, p^\star) \le 0.74$)
* **Unique Core Minimizer & Global Uniqueness Glue (`d <= 4.98999999999e-4`):** Formalized directly in Lean 4 (`RootUnique.lean`, `N11LocalBasin.lean`, `ArchiveRoot.lean`, `GlobalAssemblyTriangulated.lean`), interval-jet convexity and Newton-Krawczyk contraction isolate a unique stationary root $z^\star$ in the $10^{-18}$ core cube, while wide gauge registration (`physicalCore_chart_registration` via `chart_coverage_wide`) maps every `PhysicalCore` configuration via $O(3) \times S_{11}$ into the $|z_j - \text{center}_j| \le \frac{47}{20000}$ chart cube where strict quadratic growth forces $z = z^\star$ upon energy equality.
* **Eight Continuous Radial Shell Bands (`[1/10000, 37/50]`):** Eight contiguous bands (`early`, `noLocalizer`, `nearestCopy`, `annuli`, `registered`, `november`, `bridge`, and `last`) cover `[0.0001, 0.74]` with outward chart-registration guards exceeding the quotient-to-chart distortion bound, yielding $E(p) \ge U > E(p^\star)$. The outermost band `[0.731624375, 0.74]` combines an interior $27.07^\circ$ cone certificate with an exact disjoint partition of all **8,192** exterior angular-radial half-cells (`3,235 + 715 + 448 + 229 + 97 + 3,468 = 8,192`).

### 2. Exterior Delaunay Regime ($d(p, p^\star) > 0.74$)
* **Pair-Dot Cap & Covering Radius (`caps`, `ceilings`):** A 14-window stationary pair-dot price chain proves $\max_{i \ne j} \langle p_i, p_j \rangle < 0.5667263$, and a 9-window covering-radius chain proves $R_{\text{cov}}(p) < 51.50^\circ$.
* **Spherical Convex-Hull Triangulation (`TrackB`, Lean 4 Kernel):** Because $R_{\text{cov}}(p) < 90^\circ$, the origin lies strictly inside $\operatorname{conv}\{p_0, \dots, p_{10}\}$. Projecting supporting facets to $S^2$ and fan-triangulating any coplanar polygonal facets via Schlegel projection yields a valid 18-face, 27-edge spherical triangulation (`TrackB.hull_triangulates_competitive`).
* **1,249-Graph Catalog Completeness (`TrackA`, Lean 4 Kernel):** Starting from $K_4$ ($N=4$) and verifying minimum-degree edge contractions / vertex splits across $N = 4 \to \dots \to 11$, Lean 4 verifies in-kernel that every 11-vertex spherical triangulation is isomorphic to one of **1,249** cataloged graphs (`catalog_complete`).
* **Degree $\le 6$ Filter & 44-Graph Closure (`degree`, `graphs`):** Exact spherical-excess and 1-ring Coulomb bounds rule out vertices of degree $\ge 7$, leaving exactly **44** candidate graphs (`27` earlier + `17` active). Twelve graphs are infeasible by pure spherical geometry; the remaining 32 graphs (culminating in the 4-automorphism graph `G724` and 2-automorphism graph `G726`) are closed via `Q = 2^{72}` spherical triangle/tetrahedron dot propagation, OBBT tightening, Farkas certificates, and exact rational dual energy certificates ($E > U$).

---

## Three-Layer Verification Boundary

In strict adherence to formal verification standards, we separate the proof audit into **three explicit verification layers** so that no component's scope is overstated (see [`PROOF_ARCHITECTURE.md`](PROOF_ARCHITECTURE.md) for the complete 1-to-1 specification table):

| Layer | Engine | Exact Scope Verified (and What Is Not) |
|---|---|---|
| **1. Formal Geometry, Topology & Global Uniqueness Assembly** | **Lean 4.29.1 Kernel** (`lean/`) | Proves minimizer existence & stationarity, `10⁻¹⁸` core root uniqueness, wide `PhysicalCore → 47/20000` gauge registration, Track B (3D convex-hull Euler triangulation), Track A (1,249-graph catalog completeness), 44-graph degree-$\le 6$ reduction, cap/radius implications, and global optimality + $O(3) \times S_{11}$ uniqueness (`global_unique_from_receipts`, `global_unique_for_unique_root_from_receipts`). Depends **only** on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`). |
| **2. Structural, Partition, `Q = 2^72` Tree, Grid & SHA-256 Audit** | **Pure-Rust `BigRational` Verifier** (`rust-verifier/`) | Zero Python or solver dependency. Recomputes interval seams (`caps` 14 windows, `ceilings` 9 windows, `Root` 45 sub-shells), 8,192-slot exterior partition bijection, 1,249-catalog & 44-graph census bijection, `degree` 9/10 geometry + $193^3$ rational grids + CSC `PENCIL × dual` dropped-row debits, graph automorphisms, full **`Q = 2^72` spherical dot propagation & OBBT/B&B tree replay** (including `sym_ancestors` stages and `.npz` `certbox` inclusion) across all `G724` pieces, and SHA-256 receipt chains. **Does not perform PSD / $LDL^\top$ checks or recompute SDP dual lower bounds (`signed_lower`, `lower`, `paid_margin`) from `.npz` witnesses—it reads those values from SHA-256-verified JSON receipts.** |
| **3. Zero-Solver Conic & Shell Dual Replay (Sample-Verified Across 5 Families)** | **Python (`Fraction`) + C++17 Kernels** (`scripts/replay_samples.py` + `data/side_experiments/`) | Bundles the `Core6` graph conic replay engine (`dispatch.py`, `terminal_replay.py`, `literal_dual.py`, `g724_lin_exact.py`, `angle_t2/t2.cc`) and `Root` shell Bernstein/Gram replay engine (`dyadic_shell.py`, `price.py`, `integer_gram.cpp`). Cold-tested from the unpacked release archive with **bit-for-bit exact rational agreement across five representative samples** (`G724` plain energy leaf, `G724` `lin_root.ip` leaf, `G726` energy leaf, `active` `G426` energy leaf, and `Root` Band 2 `pure_22_24` all 5 controls; recorded in [`ledgers/SAMPLE_REPLAY_VERIFICATION.json`](ledgers/SAMPLE_REPLAY_VERIFICATION.json)). Other historical receipt families (`Farkas`/`OBBT` intermediates, `degree`, `caps`/`ceilings`, `EARLIER27`, `G725`/`G1155`, other `Root` bands, `QROOT`) were not re-run in this 5-sample check. **Calls no optimization solver**; requires `numpy`, `scipy`, `clarabel` (imported at top level by `obbt_core6_sealer.py`; solver never invoked), and a C++17 compiler. |

---

## Quick Start (Reproducing Verification)

### Prerequisites
* **Rust** (`>= 1.80`, via `rustup`) — for Layer 2 (`rust-verifier`)
* **Lean 4** (`leanprover/lean4:v4.29.1`, via [`elan`](https://github.com/leanprover/elan)) — for Layer 1 (`lean/`)
* `curl`, `tar`, `shasum` (or `sha256sum`)
* *(Optional, for Layer 3 sample dual replay)*: Python 3.10+ with `numpy`, `scipy`, `clarabel` (top-level import only), and `c++` (C++17)

### End-to-End Layer 1 + Layer 2 Verification
```bash
git clone https://github.com/trinitylabs-ai/thomson-n11.git
cd thomson-n11
./scripts/verify_all.sh
```

`verify_all.sh` automatically:
1. Downloads, SHA-256-verifies, and stream-extracts the certificate bundle (`thomson-n11-certificates-v1.0.tar.gz`, ~`5.83 GiB` compressed across 4 split parts / ~`6.84 GiB` extracted) from GitHub Releases into `data/` (automatically deleting `data/` and failing if any SHA-256 check fails; upload the `v1.0.0` release assets before or alongside the initial push so CI can stream-fetch them),
2. Runs the Pure-Rust structural/tree/hash verifier across `degree`, `caps`, `ceilings`, all 8 `Root` bands (including all 8,192 exterior half-cells), and all 44 Delaunay graphs (`cargo run --release`),
3. Builds the `ThomsonN11` Lean 4 package (`lake build`) and audits `#print axioms` (`scripts/check_axioms.sh`).

### Re-Running Layer 3 Five-Sample Cold Dual Replay
With `data/` unpacked, run the committed standalone driver [`scripts/replay_samples.py`](scripts/replay_samples.py) to cold-recompute any or all of the five verified sample certificates (`g724-plain`, `g724-lin`, `g726`, `g426`, `band2`, or `all`) from their `.npz` dual witnesses and assert bit-for-bit equality against the archived receipts:
```bash
# Recompute all 5 sample families (G724 plain, G724 --lin, G726, G426, and Root Band 2 Bp0..Bp4):
python3 -B scripts/replay_samples.py --sample all

# Or run only the Root Band 2 ([0.22, 0.24] pure_22_24, 5 Bernstein controls) replay:
python3 -B scripts/replay_samples.py --sample band2
```

---

## Symmetry & Branching Notes on `G724` and Lessons for $N = 13+$

In `G724` ($|\operatorname{Aut}(G_{724})| = 4$, closed across 15 fresh outer pieces totaling **789 exact energy leaves** and **24,615 applied exact rows** in `G724_WHOLE_CLAUDE.json`, plus `E7` empty and 6 QROOT-absorbed pieces):

* **What Was Used in the Frozen `G724` Certificates:**
  1. *Preorder-verified ancestor symmetry-restoring tightening (`sym_ancestors`):* When a left child $L = \{t_p \le m\}$ of a $\operatorname{Stab}(B)$-stabilized node is already closed earlier in preorder traversal, the right sibling $R$ is tightened by the symmetric halfspaces $\{t_{g(p)} \ge m\}$ for $g \in \operatorname{Stab}(B)$. In the archived state files, `sym_ancestors` stages appear **only in `CaseA_H01_E7_lo` (`4` stages) and `CaseA_H02_E2_lo` (`3` stages)**, with **`0` stages in `CaseA_H03` and all other 12 pieces**, and **`0` `sym_closed` leaves across all 15 pieces**. Note: `G724_WHOLE_CLAUDE.json` records this `12-06` `g724_fast.py` verifier extension (`8de1786c`) as *"Needs independent review"*; while [`rust-verifier/src/graphs_all.rs`](rust-verifier/src/graphs_all.rs) (`replay_g724_fast_tree`) independently verifies at `Q = 2^{72}` that the archived trees conform to the `sym_ancestors` transition rule, independent review of the rule's mathematical soundness itself remains open.
  2. *Canonical twin / asymmetric primal-cluster splitting:* Implemented in `g724_fast.py` during branch-and-bound search to isolate boundary-clustered SDP pseudo-moment violations (choice of binary split threshold does not affect soundness because both child intervals `[lo, mid]` and `[mid, hi]` are verified at `Q = 2^{72}`).

* **Future Directions for $N = 13+$:**
  1. **Root-Level $\operatorname{Aut}(G)$-Symmetric Piece Cuts:** Preserving full $|\operatorname{Stab}(B)| = 4$ symmetry from depth 0 across all outer piece cuts (avoiding asymmetric initial cascade ordering) compresses OBBT pair orbits from $55 \to 19$ ($V_4$) or $55 \to 31$ ($\mathbb{Z}_2$) throughout upper tree levels.
  2. **Incoming-Box $\operatorname{Aut}(G)$ Subsumption (`sym_closed`) with Outward Overlap Guards:** Caching closed incoming boxes $Y_N$ prior to node-local OBBT modulo $\operatorname{Aut}(G)$ with canonical twin thresholds and a tiny $10^{-10}$ outward overlap guard eliminates redundant symmetric subtrees caused by floating-point midpoint drift.
  3. **$\operatorname{Stab}(B)$-Invariant Block-Diagonal SDP Reduction:** Decomposing the $12 \times 12$ Gram / three-point SOS blocks into $\mathbb{Z}_2$ or $V_4$ isotypic components on symmetry-restored nodes reduces per-solve interior-point cost without weakening the conic relaxation.

---

## Repository Structure

```text
thomson-n11/
├── lean/                   # Layer 1: Standalone Lean 4.29.1 package (Mathlib pinned)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── lean-toolchain
│   └── src/
│       ├── GlobalAssemblyTriangulated.lean   # Global optimality + O(3)×S₁₁ uniqueness & #print axioms
│       ├── RootUnique.lean                   # Core 10⁻¹⁸ root uniqueness & global assembly
│       └── census_bridge/triangulation/      # Track A (1,249 catalog) & Track B (3D hull Euler)
├── rust-verifier/          # Layer 2: Pure-Rust structural, partition, Q=2^72 tree & SHA-256 verifier
│   ├── Cargo.toml
│   └── src/
│       ├── main.rs
│       ├── rational.rs     # Exact BigRational, IEEE-754 f64 conversion, rigorous trig/sqrt
│       ├── angle_boxes.rs  # Bit-exact Q = 2^72 spherical dot propagation & automorphisms
│       ├── degree.rs       # Stage 1: degrees 9/10 geometry, 193^3 grids & CSC dropped-row debits
│       ├── caps_ceilings.rs# Stage 1: 14 pair-cap & 9 covering-radius window seams
│       ├── root_bands.rs   # Stage 2A: 8 Root bands [10^-4, 0.74] seams + 8,192 exterior slots
│       └── graphs_all.rs   # Stage 2B: 44-graph census, SHA chains & Q = 2^72 G724 tree replay
├── ledgers/                # SHA-256 manifests & sanitized 5-sample dual-replay comparison ledger
├── scripts/                # verify_all.sh, check_axioms.sh, fetch_certificates.sh, replay_samples.py
├── PROOF_ARCHITECTURE.md   # Three-layer verification boundary & 1-to-1 Lean premise specification
├── PROVENANCE.md           # Development timeline & mathematical literature references
└── LICENSE                 # MIT License
```

## License

Released under the [MIT License](LICENSE). Copyright (c) 2026 Trinity Labs AI.
