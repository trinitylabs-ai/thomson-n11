# Verified Global Optimality for the N = 11 Thomson Problem

[![Verify Proof](https://github.com/trinitylabs-ai/thomson-n11/actions/workflows/verify.yml/badge.svg)](https://github.com/trinitylabs-ai/thomson-n11/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.29.1-3b82f6.svg)](lean/lean-toolchain)
[![Verifier](https://img.shields.io/badge/Verifier-Rust%20%2B%20Exact%20Dual%20Replay-dea584.svg)](rust-verifier/)

A machine-checkable global optimality and uniqueness proof suite for the classical **11-electron Thomson problem** (minimizing pairwise Coulomb potential energy $\sum_{0 \le i < j < 11} |p_i - p_j|^{-1}$ over unit-sphere configurations `p ∈ (S²)¹¹`).

Proved in **Lean 4.29.1** (`global_unique_from_receipts` and `global_unique_for_unique_root_from_receipts` in [`lean/src/GlobalAssemblyTriangulated.lean`](lean/src/GlobalAssemblyTriangulated.lean), conditional only on the three external exact rational certificate bundles `bands`, `caps`, `graphs` audited in this repository; both the maximal-degree bound [`lean/src/Deg78/`](lean/src/Deg78/) and all nine covering-radius ceiling windows `[51.50°, 180°]` [`lean/src/CapCeil/`](lean/src/CapCeil/) are proved in Lean 4.29.1, with pure-kernel soundness modules and Stage-1 `native_decide` leaf certificate checks on `w7..w0`): every globally minimal 11-point configuration on `S²` is isometric—up to `O(3)` orthogonal transformation (`ColumnsOrthonormal`, including reflections) and vertex relabeling (`S₁₁`)—to the unique isolated `C₂ᵥ` edge-contracted icosahedral equilibrium `p* = configuration(z*)` with energy

$$
E(p^*) \le \frac{40596450508190606}{10^{15}} < U = \frac{40596450508190617}{10^{15}} = 40.596450508190617.
$$

---

## Appendix

* **[Proof Idea Summary](docs/PROOF_OVERVIEW.md)** — Quotient-distance partition at `d(p, p*) = 0.74`, near-root shell bands, and exterior 1,249 → 44 Delaunay triangulation closure.
* **[Proof Architecture & Three-Layer Verification Boundary](PROOF_ARCHITECTURE.md)** — Exact verification scope across the Lean 4.29.1 kernel, Pure-Rust `BigRational` structural/`Q = 2^72` verifier, and zero-solver Python/C++17 dual replay.
* **[Reproducing Verification & Repository Structure](docs/REPRODUCING.md)** — End-to-end verification (`./scripts/verify_all.sh`), six-sample cold dual replay (`scripts/replay_samples.py`), and directory layout.
* **[Symmetry & Branching Notes on `G724`](docs/SYMMETRY_NOTES.md)** — `sym_ancestors` audit notes on `G724` and symmetry-preserving OBBT/SDP lessons for `N ≥ 13`.
* **[Provenance & Literature References](PROVENANCE.md)** — Development timeline, classical references, and prior formalizations.
* **[License](LICENSE)** — MIT License.
