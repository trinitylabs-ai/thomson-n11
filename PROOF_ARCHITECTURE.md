# Proof Architecture & Three-Layer Verification Specification

This document specifies the exact mathematical and computational boundary across the **three verification layers** of `thomson-n11`:
1. **Layer 1 — Lean 4.29.1 (`lean/src/`):** Topological, geometric, local-basin, gauge-registration, global optimality, and global `O(3) × S₁₁` uniqueness theorems, the maximal vertex degree `≤ 6` bound for exterior competitive triangulations (`Deg78/`, `[pure_kernel]`), and all nine covering-radius ceiling windows `w0 .. w8` covering `[51.50°, 180°]` (`CapCeil/`, `[pure_kernel]` soundness modules + `w8`, with Stage-1 `native_decide` leaf certificate checks on `w7 .. w0`).
2. **Layer 2 — Pure-Rust `BigRational` Verifier (`rust-verifier/`):** Interval/annulus seam continuity, 8,192-cell exterior partition bijection, 1,249-catalog & 44-graph census bijection, `degree` 9/10 geometry + `193³` rational grids + CSC `PENCIL × dual` dropped-row debits (a redundant cross-check since `degree` became a Lean theorem), `G725`/`G1155` hybrid cascade + `gx` compact tree replay and `G724` `Q = 2^72` spherical propagation & OBBT/B&B tree replay (including `.npz` `certbox` inclusion and `sym_ancestors`), and SHA-256 receipt pinning. *(No PSD / `LDLᵀ` check and no SDP dual lower-bound recomputation in Rust.)*
3. **Layer 3 — Zero-Solver Python (`Fraction`) + C++17 Exact Dual Replay (`scripts/replay_samples.py` + `data/side_experiments/`):** Rebuilds unpresolved `Core6` graph conic pencils and `Root` spherical Bernstein polynomials from scratch, repairs dual cones (`LLᵀ` / 128-bit integer Cholesky row-sum PSD check + exact SOC projection + C++17 `angle_t2` grid audit), and recomputes rational `signed_lower` / `normalized` receipt values from archived `.npz` dual witnesses without calling any optimization solver (cold-verified bit-for-bit across six representative samples in [`ledgers/SAMPLE_REPLAY_VERIFICATION.json`](ledgers/SAMPLE_REPLAY_VERIFICATION.json)).

### Shipped Release Bundle Scope & `source_digest` Exclusions (`v1.1.0`)
* **Shipped Verification Scope:** The `v1.1.0` release archive (`thomson-n11-certificates-v1.1.tar.gz`, `12,962` SHA-256-pinned files) supports **100% of Layer 1** (`scripts/check_axioms.sh`, recorded in [`ledgers/LEAN_AXIOM_VERIFICATION.json`](ledgers/LEAN_AXIOM_VERIFICATION.json)), **100% of Layer 2** (`rust-verifier` across `degree`, `caps`, `ceilings`, all 8 `Root` bands, and all 44 Delaunay graphs, recorded in [`ledgers/RUST_VERIFICATION_V1_1_0.json`](ledgers/RUST_VERIFICATION_V1_1_0.json)), and **Layer 3 cold dual replay on the 6 representative samples** (`scripts/replay_samples.py`, plus full Layer-3 `.npz` witness availability for all `3,477` `G724`, `416` `G1155`, `402` `G725`, and `G726` / `G426` leaf certificates).
* **Excluded Intermediate `source_digest` Files (`22,685` paths):** Individual `_PHYSICAL.json` receipts record SHA-256 provenance pointers in `source_digest` to `22,685` intermediate dual-replay artifacts that are intentionally **omitted from the release archive**: `4,499` exported `.json.gz` conic models, `4,499` `_ANGULAR.json` files, `4,499` `TERM_*_LOCAL.json` files, `4,499` `_GLOBAL.json` files, `4,499` scratch metadata `.json` files (together `≈ 2.2 GiB`, with scratch metadata `.json` also recording build-host working paths), and `190` `.npz` witnesses belonging to the `active_whole` Farkas chains (`G853`, `G854`, `G727`, `G963`, `G257`).
* **Non-Replayable `active_whole` Farkas Chains & Pruned Exports:** Because those `190` `.npz` witness files for `G853 / G854 / G727 / G963 / G257` are not shipped in the release bundle, those five `active_whole` Farkas chains are verified at Layer 2 (via SHA-256 receipt pinning and rational positivity in `GRAPH_WHOLE_STATUS.json`) and cannot be cold-recomputed at Layer 3 from the release archive. In addition, `202` intermediate `.json.gz` model-export files referenced by `source_digest` (`G853`: `51` + `1` `G853_FINAL_FK`; `G854`: `51` + `1` `G854_FINAL_FK`; `G727`: `44` + `1` `G727_FINAL_FK`; `G963`: `23` + `1` `G963_FINAL_FK`; `G257`: `16` + `1` `G257_FINAL_FK`; `G426_FRESH`: `6`; and `G724_Q_WHOLE` / `G724_Q_H08..H12`: `6`) were pruned from the research workspace prior to `v1.1.0` packaging.

---

## 1. Top-Level Lean 4 Theorems

In [`lean/src/GlobalAssemblyTriangulated.lean`](lean/src/GlobalAssemblyTriangulated.lean):

```lean
theorem global_from_receipts
    (bands : RootCover.ExternalBands)
    (ext   : ExteriorReceipts) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z)

theorem global_for_unique_root_from_receipts
    (bands : RootCover.ExternalBands)
    (ext   : ExteriorReceipts) :
    (∃! z, z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) ∧
    ∀ z, z ∈ N11Root.cube N11Root.rT → (∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) →
      IsGlobalMinimum (configuration z)

theorem global_unique_from_receipts
    (bands : RootCover.ExternalBands)
    (ext   : ExteriorReceipts) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) ∧
      ∀ p : Configuration 11, IsGlobalMinimum p →
        ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
          ColumnsOrthonormal B ∧ rotate B (p ∘ σ) = configuration z

theorem global_unique_for_unique_root_from_receipts
    (bands : RootCover.ExternalBands)
    (ext   : ExteriorReceipts) :
    (∃! z, z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) ∧
    ∀ z, z ∈ N11Root.cube N11Root.rT → (∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) →
      IsGlobalMinimum (configuration z) ∧
      ∀ p : Configuration 11, IsGlobalMinimum p →
        ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
          ColumnsOrthonormal B ∧ rotate B (p ∘ σ) = configuration z
```

### Kernel & Stage-1 `native_decide` Axiom Audit
Running `./scripts/check_axioms.sh` verifies zero `sorryAx` and zero user-defined `axiom` across two explicit tiers:
1. **`[pure_kernel]`** (`Thomson.Degree78.degree_le_six`, `physicalCore_chart_registration`, `Thomson.Cap55.w8_row`, `Thomson.CapHigh.high_dot`, `DC2Fast.check_of_checkTR`, and all `Thomson.Cap3.*` soundness modules): depend **exclusively** on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `Lean.ofReduceBool` or `Lean.trustCompiler`.
2. **`[stage1_native_decide]`** (`Thomson.CapCeil.physical_rows`, `ExteriorReceipts.toExteriorInputs`, and `global_*_from_receipts`): depend only on `propext`, `Classical.choice`, `Quot.sound`, and compiler-synthesized Stage-1 `native_decide` leaf certificate checks from `CapCeil` windows `w7 .. w0` (`Thomson.{Cap7,Cap3,CapW0..CapW6}.*._native.native_decide.ax_*`), with zero `sorryAx` and zero custom axioms.

---

## 2. What Is Proved Inside the Lean 4 Kernel (Layer 1)

1. **Existence & First-Order Stationarity of Global Minimizers (`EnergyMinimizerExists.lean`, `SphereStationarity.lean`, `MinimizerStationary.lean`):**
   Compactness of `(S²)¹¹`, collision avoidance below finite energy thresholds, and vanishing tangential Coulomb first variation (`Stationary p`) at any global minimizer.
2. **Core Newton-Krawczyk Uniqueness, Wide Gauge Registration & Global Uniqueness (`N11LocalBasin.lean`, `N11ChartCoverageWide.lean`, `RootUnique.lean`, `GlobalAssemblyTriangulated.lean`):**
   Existence and uniqueness of the stationary root `z*` in the `10⁻¹⁸` 19-dimensional gauge-fixed chart cube, strict superiority `E(configuration z*) ≤ 40596450508190606 / 10^15 < U = 40596450508190617 / 10^15`, alignment of every `PhysicalCore` configuration (`d ≤ 4.98999999999e-4`) via `O(3) × S₁₁` into the `|zⱼ − centerⱼ| ≤ 47/20000` chart cube (`physicalCore_chart_registration`), and strict quadratic growth forcing `z = z*` for every global minimizer.
3. **Quotient-Distance Registration & Copy Halfspaces (`ArchiveRoot.lean`, `CapChain.lean`, `RadiusCover.lean`):**
   Attainment of the infimum quotient product-angle distance `d(p, p*)` over `O(3) × S₁₁`, derivation of the stationary pair-dot bound $\max_{i \ne j} \langle p_i, p_j \rangle < 0.5667263$ from `caps`, and derivation of the covering-radius bound `R_cov(p) < 51.50°` from `ceilings`.
4. **Track B — 3D Spherical Convex-Hull Euler Triangulation (`census_bridge/triangulation/`):**
   Every collision-free 11-point configuration on `S²` with covering radius `R_cov < 90°` has `0 ∈ int conv(p)`, all 11 points as extreme vertices, and admits a valid supporting-plane `BoundaryMesh` spherical triangulation with `V = 11, E = 27, F = 18` (handling arbitrary coplanar polygonal facets via 2D Schlegel projection and fan triangulation).
5. **Track A — 1,249-Graph Catalog Completeness (`census_bridge/triangulation/`):**
   Inductive minimum-degree (`deg ∈ {3, 4, 5}`) chordless-edge contraction from `N = 11` down to `K₄` (`N = 4`) together with kernel-checked inverse vertex-split certificates across all intermediate levels `N = 4 … 11`, proving that every 11-vertex spherical triangulation matches one of the 1,249 canonical graphs up to vertex permutation.
6. **Degree ≤ 6 Reduction & Global Assembly (`CatalogDegreeTableData.lean`, `GlobalAssembly.lean`, `GlobalAssemblyTriangulated.lean`):**
   Filtering the 1,249 canonical graphs by maximal vertex degree `≤ 6` yields the exact 44-element set `degreeSixIds`, and combining `ExternalBands` (`d ≤ 0.74`) with `ExteriorReceipts` (`d > 0.74`) closes both global optimality and global uniqueness up to `O(3) × S₁₁`.
7. **Maximal Vertex Degree `≤ 6` (`Deg78/`, `Thomson.Degree78.degree_le_six`, `[pure_kernel]`):**
   For a competitive exterior configuration, with the pair cap from `caps` and the covering radius `< 51.5°` from `ceilings`, every vertex of a `BoundaryMesh` triangulation has at most six neighbours. Degrees 9 and 10 are excluded by link-angle bounds (`Deg78/Angle78.lean`, `Thomson.Degree9.degree_le_eight`); degrees 8 and 7 by exact rational SDP dual star certificates unpacked as kernel data and checked by `decide` (`Deg78/Final8.lean` `no_degree_eight`, `Deg78/Final7.lean` `no_degree_seven`): a vertex of degree 8 or 7 forces `E(p) > U`.
8. **Covering-Radius Ceiling Closure `[51.50°, 180°]` (`CapCeil/`, `Thomson.CapCeil.physical_rows`, `[stage1_native_decide]`):**
   Proves `CoveringRadius.PhysicalRows comparisonU` across all nine covering-radius windows `w0 .. w8` under pair cap `283449 / 500000`: `w8` (`[55°, 180°]`) via empty-cap SDP dual certificate (`Cap55Win.lean`, `[pure_kernel]`), `w7` (`[53.25°, 55°]`) via `(1, 10)` marked-cap certificate (`Cap7Win.lean`), `w6 .. w3` (`[52.25°, 53.25°]`) via universal `(3, 8)` circumcircle-cap three-point certificates (`CapW6Win .. CapW3Win`), and `w2 .. w0` (`[51.50°, 52.25°]`) via stationary `(3, 8)` circumcircle-cap + tangential force/balance/Dirichlet certificates (`CapW2Win .. CapW0Win`), plus auxiliary `[pure_kernel]` closure of `caps` window `w13` (`CapHigh.lean`). All geometric, PSD, Legendre, Bachoc-Vallentin, pivot, and stationarity soundness theorems (`Cap3Geom .. Cap3Row`, `Cap3ForceNrm`, `DC2Fast`) are 100% `[pure_kernel]`; leaf polynomial/certificate `Bool` checks on `w7 .. w0` use `by native_decide`. Discharging both `degree` and `ceilings` reduces `ExteriorReceipts` to two fields (`caps`, `graphs`).

---

## 3. 1-to-1 Specification Table for External Exact Premises (Layer 2 vs. Layer 3)

| Lean Premise | Lean Type / Quantifier | Archived Certificate Data | Layer 2: What `rust-verifier` Verifies | Layer 3: What Python (`Fraction`) + C++17 Replay Verifies |
|---|---|---|---|---|
| `bands` | `RootCover.ExternalBands`: 8 contiguous `Band lo hi` hypotheses covering `d ∈ [10⁻⁴, 37/50]` | `EARLY_ROOT.json`, 5 `pure_*`, 5 `tight_*`, `VERIFIED_ANNULI.json` (3), `REGISTERED_46_69.json` (24), `COVERAGE.json` (6), `STATIONARY.json`, `COMPLETE.json`, `JOINT_BUDGET_V4.json`, `TARGET.json`, `ADOPTED.json`, `FROZEN_FINAL.json` + `.npz` Gram matrices | Exact rational endpoint continuity `1/10000 → 37/50` across 45 sub-shells; outward chart-guard padding `≥ 7 × 10⁻¹²`; disjoint **8,192 / 8,192** exterior half-cell bijection (`3,235 + 715 + 448 + 229 + 97 + 3,468`); SHA-256 pins; reads `lower` / `physical_lower` / `ordinary_E_minus_U > 0` from JSON receipts. | `root_late/dyadic_shell.py`, `price.py`, `early_root/*.py`, `integer_gram.cpp` (`gram_kernel`): rebuilds the 55-pair pullback & degree-6 spherical Bernstein control polynomials, verifies 128-bit integer Cholesky row-sum PSD bounds on `1539 × 1539` `Q44` Gram matrices, and recomputes `normalized` / `ordinary_E_minus_U` bit-for-bit. |
| `ext.caps` | `CapChain.PhysicalPrices U`: 14 pair-dot windows covering `m ∈ [0.5667263, 1)` (first 7 under `Stationary`, last 7 unconditional) | `cap/CAP_STATIONARY_CHAIN.json`, `cap/CAP_SIX_WINDOWS.json`, prior window receipts | Exact rational seam continuity across all 14 windows (`0.5667263 → 1`), stationarity flags, SHA-256 pins on `prior_inputs`, and positive `E_minus_U` margin values read from JSON receipts. | Dual/SOS window verifier scripts produce the signed rational lower bounds in `CAP_STATIONARY_CHAIN.json` without trusting floating-point solver status. |
| `ceilings` *(no longer a premise)* | Proved in Lean: `Thomson.CapCeil.physical_rows` ([`lean/src/CapCeil/Ceilings.lean`](lean/src/CapCeil/Ceilings.lean)); 9 covering-radius windows covering `R_cov ∈ [51.5°, 180°]` under pair cap `283449 / 500000` (`[pure_kernel]` soundness + `w8`; `[stage1_native_decide]` leaf certificate checks on `w7 .. w0`). The data and checks below are kept as a redundant Layer 2 cross-check. | `ceiling/physical/PHYSICAL_CEILING.json`, `ceiling/rest/COVERING_SUFFIX.json` | Exact rational window seam match (`51.5° → 180°`), stationarity flags on the first 3 windows, and dominance of receipt rational lower bounds read from JSON over `10⁻⁶`. | Exact rationalized covering-radius window evaluation scripts generate the signed window excesses in `PHYSICAL_CEILING.json` and `COVERING_SUFFIX.json`. |
| `degree` *(no longer a premise)* | Proved in Lean: `Thomson.Degree78.degree_le_six caps ceilings` ([`lean/src/Deg78/Degree.lean`](lean/src/Deg78/Degree.lean)); maximal vertex degree `≤ 6` for every exterior competitive `BoundaryMesh`. The data and checks below are kept as a redundant cross-check. | `degree7_only/DEGREE_BOUND.json`, `HIGH_DEGREES.json`, `ANGLE_7/8.json`, `RECIP_7/8.json`, `CORE_7/8.json`, `PHYSICAL_7/8.json`, `PENCIL.npz`, `SOLUTION.npz` | Recomputes geometric impossibility of degrees 9 & 10, exhaustive `193³` rational grid bounds (`ANGLE_7/8`, `RECIP_7/8`), and exact CSC `PENCIL × dual` dropped-row debits; checks equality and positivity against `paid_minus_decimal_U_exact` and `core` debit read from SHA-pinned JSON receipts (no PSD check in Rust). | Exact conic replay (`literal_dual.py` / `degree7_only` scripts) verifies PSD / SOC cone feasibility of `SOLUTION.npz` against `PENCIL.npz` to establish `paid_minus_decimal_U_exact`. |
| `ext.graphs` | Exclusion of all 44 `Registered.Cell g p` graphs (`g ∈ degreeSixIds`) for competitive `p` with `d(p, p*) > 37/50` | `hull_catalog11_splittrace.json`, `EARLIER27_LEDGER_V3.json`, `GRAPH_WHOLE_STATUS.json`, `G725/G1155_SOURCES.json`, `FINAL_GX_SELECTION.json`, `WHOLE_G726_CLAUDE.json`, `FINAL_G724_SELECTION.json`, `REVERIFY_SUMMARY.json`, `FAST_G*`, `.npz` & `_PHYSICAL.json` | Verifies 1,249-catalog SHA & 27+17 census bijection; checks SHA-256 pins and positive receipt values (`signed_contradiction`, `min_signed_E_minus_U`, piece `value`, `E7` `gap`, and `G724_Q_*_AUDIT` `passed` & `conservative_excess`); recomputes `G725`/`G1155`/`G726`/`G724` automorphisms and full **`Q = 2^72` 13-pass spherical propagation, OBBT/B&B tree & hybrid cascade replay (incl. `sym_ancestors`), and `.npz` `certbox` inclusion** across `G724` (`3,477` exact certs), `G1155` (`416` exact certs), and `G725` (`402` exact certs) (reading `signed_lower` / `zero_objective_lower` from SHA-matched `_PHYSICAL.json`). | `angle_t2/dispatch.py`, `terminal_replay.py`, `literal_dual.py`, `chord_reprice.py`, `g724_lin_exact_mt.py`, `qroot_replay.py`, and C++17 `angle_t2/t2.cc`: rebuilds unpresolved `Quad4Face18SDP` / `LinRootSDP` CSC pencils, repairs PSD (`LLᵀ` rowwise `ℓ₁` bump) & SOC cones in exact `Fraction` arithmetic, checks `lin_root.ip` row identity & `QROOT` box bindings, and recomputes `signed_lower` / `zero_objective_lower` bit-for-bit from `.npz` duals (no solver called; imports `numpy`, `scipy`, `clarabel`). |

---

## 4. Analytical & Interface Notes

1. **Chart-to-Quotient Radius Registration (`d ≤ 0.74`):** Each shell certificate pads its radial chart interval outward (by `7 × 10⁻¹²` on `[0.22, 0.69]` and `2 × 10⁻¹²` to `4 × 10⁻¹⁰` on `[0.69, 0.74]`) to absorb the exact rational distortion bound between quotient geodesic distance `d(p, p*)` and gauge-slice coordinate norm `‖z‖`.
2. **Linearized Root Separation Row (`lin_root.ip` on `G724` / `G726`):** Outer pieces of `G724` (with `nearest_root_premise: true`) and `Sliver_E8` of `G726` incorporate the certified halfspace $\sum_{i < j} g_{ij} \langle p_i, p_j \rangle \le c_{\mathrm{cut}}$ implied by `d(p, p*) ≥ 0.740`, with exact rational registration slack `> 5.7556 × 10⁻⁵` (`linroot/tol11_long_JOIN.json`). For freshly solved `G724` certificates outside the frozen occurrence inventory, `g724_lin_exact.py` borrows the graph-level row definition from a registered `G724` file while still enforcing coefficient-by-coefficient row equality via `terminal_replay.extra_matrix_check` and recording a `_LINBIND.json` sidecar.
3. **`G724` Central & `H08–H12` QROOT Audit Linkage:** `G724_Q_WHOLE_AUDIT.json` and `G724_Q_H08..H12_AUDIT.json` store SHA-256 pointers (`original_physical_receipt`, `original_q`) rather than inline 55-pair box bounds; Layer 2 (`rust-verifier`) pins the audit JSON SHAs directly in `graphs_all.rs` and checks `passed == true` and `conservative_excess > 0`, while Layer 3 (`qroot_replay.py` + `PIECE_RADIUS.json`) verifies the box-to-receipt chain.
