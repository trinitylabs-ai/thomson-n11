# Development Timeline & References

## 1. Chronological Development Summary

This `N = 11` Thomson formalization and certificate suite was developed as part of a program on numerical-to-formal global optimization (`N = 5, 6, 7, 9, 10, 11`):

* **2026-11-14 – 2026-11-17 UTC:** Exact 19-dimensional gauge-fixed spherical chart parameterization (`N11ChartData`, `NormalizedSphereChart`), Newton-Krawczyk core root isolation, saddle-point catalog, and radial Taylor/Bernstein shell formulations.
* **2026-11-18 – 2026-11-24 UTC:** Positive-margin saddle balls, symmetry-copy shell transfers across radial annuli up to `ρ = 0.69`, pair-dot cap ladder reductions, and integer/rational Cholesky row-sum (`gram_kernel`) shell verification.
* **2026-11-25 – 2026-12-07 UTC:** Exterior spherical Delaunay triangulation census pipeline:
  * Enumerating and kernel-proving in Lean 4 the completeness of all **1,249** 11-vertex spherical triangulations (`TrackA`) and the existence of supporting convex-hull Euler triangulations (`TrackB`),
  * Pruning the 1,249 triangulations to **44** `deg ≤ 6` Delaunay graphs via exact spherical-excess and 1-ring Coulomb bounds,
  * Discharging the 44 graphs through `Q = 2^72` spherical dot-interval propagation, OBBT cascades, Farkas certificates, and linearized root-separation halfspaces (`lin_root.ip`),
  * Formalizing global optimality and global `O(3) × S₁₁` uniqueness in the **Lean 4.29.1 kernel** (`GlobalAssemblyTriangulated.lean`), paired with the standalone **Pure-Rust `BigRational` structural/`Q = 2^72` tree/hash verifier** and zero-solver Python (`Fraction`) + C++17 dual-replay scripts.
* **2026-12-08 – 2026-12-10 UTC (`v1.1.0` Certificate Compression & Bundle Scope):** Depth-limited high-gain OBBT, multi-depth `sym_ancestors` symmetry-restoring branching, and strong-branching tree compaction across `G724` (`25,404 → 3,477` exact certificates), `G1155` (`1,094 → 416`), and `G725` (`645 → 402`), reducing the referenced release manifest from `104,077` to `12,962` SHA-256-pinned files (`1.19 GiB` single-file release archive) under unchanged exact verification rules. Intermediate `source_digest` provenance artifacts (`22,685` paths: `4,499` each of `.json.gz`, `_ANGULAR.json`, `_LOCAL.json`, `_GLOBAL.json`, and metadata `.json` `≈ 2.2 GiB`, plus `190` `.npz` witnesses for the `G853/G854/G727/G963/G257` Farkas chains; `202` of those `.json.gz` exports were also pruned in the research workspace: `G853` `51+1`, `G854` `51+1`, `G727` `44+1`, `G963` `23+1`, `G257` `16+1`, `G426_FRESH` `6`, `G724_Q_*` `6`) are excluded from the release archive, so the shipped release verification scope is full Layer 1 (`Lean 4.29.1`) + full Layer 2 (`rust-verifier v1.1.0`) + the 6 Layer-3 cold dual-replay samples (`scripts/replay_samples.py`; `G853/G854/G727/G963/G257` cannot be cold-recomputed at Layer 3 from the release bundle).
* **Post-`v1.1.0` (2026-12, Lean degree bound):** The external `degree` receipt was replaced by a Lean 4 kernel theorem (`lean/src/Deg78/`, `Thomson.Degree78.degree_le_six`, `[pure_kernel]`): link-angle exclusion of degrees 9 and 10, and exact rational SDP dual star certificates for degrees 8 and 7, unpacked as kernel data and checked by `decide` (no `native_decide`).
* **Post-`v1.1.0` (2026-12-13, Lean covering-radius ceiling closure):** The external `ceilings` receipt was replaced by a Lean 4.29.1 theorem (`lean/src/CapCeil/`, `Thomson.CapCeil.physical_rows`) across all nine covering-radius windows `w0 .. w8` covering `[51.50°, 180°]` (plus `[pure_kernel]` closure of `caps` window `w13` in `CapHigh.lean`), with 100% `[pure_kernel]` soundness modules and `w8` (`Cap55Win.lean`), and Stage-1 `by native_decide` leaf certificate checks on `w7 .. w0`. `ExteriorReceipts` now has only two fields (`caps`, `graphs`).

---

## 2. Related Work & Attribution

We gratefully acknowledge foundational mathematical literature, general-purpose open-source software, and prior formalization milestones in spherical energy minimization:

### Classical & Mathematical Foundations
* **J. J. Thomson (1904),** *"On the structure of the atom,"* Phil. Mag. **7**(39), 237–265 — formulation of the minimum-energy `N`-charge problem on `S²`.
* **V. A. Yudin (1992),** *"Minimum potential energy of a point system of charges,"* Discrete Math. Appl. **3**(1), 75–81 — analytical global optimality proof for `N = 6` (regular octahedron).
* **N. N. Andreev (1996),** *"An extremal property of the icosahedron,"* East J. Approx. **2**(4), 459–462 — analytical global optimality proof for `N = 12`.
* **H. Cohn & A. Kumar (2007),** *"Universally optimal distribution of points on spheres,"* J. Amer. Math. Soc. **20**(1), 99–148 — linear programming bounds for spherical potentials.
* **C. Bachoc & F. Vallentin (2008),** *"New upper bounds for kissing numbers from semidefinite programming,"* J. Amer. Math. Soc. **21**(3), 909–924; **D. de Laat (2016, 2020)** — three-point and `k`-point semidefinite programming hierarchies on `S²`.
* **R. E. Schwartz (2013),** *"The five-electron case of Thomson's problem,"* Exp. Math. **22**(2), 157–186 — computer-assisted spatial subdivision proof for `N = 5`.
* **H. Peyrl & P. A. Parrilo (2008),** *"Computing sum of squares decompositions with rational coefficients,"* Theor. Comput. Sci. **409**(2), 269–281 — exact rational rounding of numeric SDP duals.

### Prior & Concurrent Computer-Assisted & Lean 4 Thomson Proofs
* **`N = 7` (`huwngtran/thomson-n7-lean`, Vals AI, 2026):** Multi-agent Lean 4 formalization proving global optimality of the pentagonal bipyramid using three-point SDP, rational `LDLᵀ` PSD certificates, and Bernstein polynomial bounds.
* **`N = 8` (L. Kryvonos, L. Liehr, & M. A. Taylor, 2026, `arXiv:2609.22077`; J. Tooby-Smith & A. Zughaid, `Thomson-N-8-Warrant`, 2026):** Computer-assisted proof and Lean 4 formalization for 8 points on the sphere (square antiprism).
* **`N = 9` (A. Karthigeyan, `aravindkarthigeyan/thomson-n9-lean`, 2026; K. Xie, *"Exact certification of irrational global minimizers from inexact sum-of-squares certificates,"* 2026):** Lean 4 formalizations proving global optimality and uniqueness of the tricapped trigonal prism (`D₃ₕ`).
* **`N = 10` (P. Graham, *"The Thomson problem for N = 10,"* Hexagon Math, 2026; K. Xie, *"Exact certification of irrational global minimizers from inexact sum-of-squares certificates,"* 2026):** Lean 4 formalizations proving global optimality and uniqueness of the bicapped square antiprism (`D₄d`).
* **`N = 11` (L. Liehr, `lukasliehr/Thomson-11-Points`, 2026):** Lean 4 formalization for 11 points on the sphere (edge-contracted icosahedron; see also `lukasliehr/Thomson-13-Points` and `lukasliehr/Thomson-14-Points` for `N = 13, 14`).

### General Software & Solvers Used in Certificate Discovery
* **Lean 4 (`v4.29.1`) & Mathlib4** — interactive theorem prover and mathematical library used for kernel formalization.
* **Clarabel** (Goulart & Chen, 2024) — interior-point conic solver used in the untrusted heuristic proposal stage prior to exact rational verification.
* **Rust (`num-bigint`, `num-rational`, `sha2`)** — used in our standalone structural/tree/hash verifier (`rust-verifier/`).
