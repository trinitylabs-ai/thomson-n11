# Proof Architecture & Three-Layer Verification Specification

This document specifies the exact mathematical and computational boundary across the **three verification layers** of `thomson-n11`:
1. **Layer 1 — Lean 4.29.1 Kernel (`lean/src/`):** Topological, geometric, local-basin, gauge-registration, global optimality, and global $O(3) \times S_{11}$ uniqueness theorems.
2. **Layer 2 — Pure-Rust `BigRational` Verifier (`rust-verifier/`):** Interval/annulus seam continuity, 8,192-cell exterior partition bijection, 1,249-catalog & 44-graph census bijection, `degree` 9/10 geometry + $193^3$ rational grids + CSC `PENCIL × dual` dropped-row debits, `G724` `Q = 2^{72}` spherical propagation & OBBT/B&B tree replay (including `.npz` `certbox` inclusion and `sym_ancestors`), and SHA-256 receipt pinning. *(No PSD / $LDL^\top$ check and no SDP dual lower-bound recomputation in Rust.)*
3. **Layer 3 — Zero-Solver Python (`Fraction`) + C++17 Exact Dual Replay (`scripts/replay_samples.py` + `data/side_experiments/`):** Rebuilds unpresolved `Core6` graph conic pencils and `Root` spherical Bernstein polynomials from scratch, repairs dual cones (`LLᵀ` / 128-bit integer Cholesky row-sum PSD check + exact SOC projection + C++17 `angle_t2` grid audit), and recomputes rational `signed_lower` / `normalized` receipt values from archived `.npz` dual witnesses without calling any optimization solver (cold-verified bit-for-bit across five representative samples in [`ledgers/SAMPLE_REPLAY_VERIFICATION.json`](ledgers/SAMPLE_REPLAY_VERIFICATION.json); other historical receipt families such as `Farkas`/`OBBT` intermediates, `degree`, `caps`/`ceilings`, `EARLIER27`, `G725`/`G1155`, other `Root` bands, and `QROOT` were not re-run in that 5-sample test).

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

### Kernel Axioms
Running `./scripts/check_axioms.sh` verifies that `ExteriorReceipts.toExteriorInputs`, `global_from_receipts`, `global_for_unique_root_from_receipts`, `physicalCore_chart_registration`, `global_unique_from_receipts`, and `global_unique_for_unique_root_from_receipts` depend **exclusively** on Lean's three standard foundational axioms:
* `propext`
* `Classical.choice`
* `Quot.sound`

No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, or user-defined `axiom` appears anywhere in the dependency cone.

---

## 2. What Is Proved Inside the Lean 4 Kernel (Layer 1)

1. **Existence & First-Order Stationarity of Global Minimizers (`EnergyMinimizerExists.lean`, `SphereStationarity.lean`, `MinimizerStationary.lean`):**
   Compactness of $(S^2)^{11}$, collision avoidance below finite energy thresholds, and vanishing tangential Coulomb first variation (`Stationary p`) at any global minimizer.
2. **Core Newton-Krawczyk Uniqueness, Wide Gauge Registration & Global Uniqueness (`N11LocalBasin.lean`, `N11ChartCoverageWide.lean`, `RootUnique.lean`, `GlobalAssemblyTriangulated.lean`):**
   Existence and uniqueness of the stationary root $z^\star$ in the $10^{-18}$ 19-dimensional gauge-fixed chart cube, strict superiority $E(\operatorname{configuration} z^\star) \le \frac{40596450508190606}{10^{15}} < U = \frac{40596450508190617}{10^{15}}$, alignment of every `PhysicalCore` configuration ($d \le 4.98999999999 \times 10^{-4}$) via $O(3) \times S_{11}$ into the $|z_j - \text{center}_j| \le \frac{47}{20000}$ chart cube (`physicalCore_chart_registration`), and strict quadratic growth forcing $z = z^\star$ for every global minimizer.
3. **Quotient-Distance Registration & Copy Halfspaces (`ArchiveRoot.lean`, `CapChain.lean`, `RadiusCover.lean`):**
   Attainment of the infimum quotient product-angle distance $d(p, p^\star)$ over $O(3) \times S_{11}$, derivation of the stationary pair-dot bound $\max_{i \ne j} \langle p_i, p_j \rangle < 0.5667263$ from `caps`, and derivation of the covering-radius bound $R_{\text{cov}}(p) < 51.50^\circ$ from `ceilings`.
4. **Track B — 3D Spherical Convex-Hull Euler Triangulation (`census_bridge/triangulation/`):**
   Every collision-free 11-point configuration on $S^2$ with covering radius $R_{\text{cov}} < 90^\circ$ has $0 \in \operatorname{int}\operatorname{conv}(p)$, all 11 points as extreme vertices, and admits a valid supporting-plane `BoundaryMesh` spherical triangulation with $V = 11, E = 27, F = 18$ (handling arbitrary coplanar polygonal facets via 2D Schlegel projection and fan triangulation).
5. **Track A — 1,249-Graph Catalog Completeness (`census_bridge/triangulation/`):**
   Inductive minimum-degree ($\deg \in \{3, 4, 5\}$) chordless-edge contraction from $N = 11$ down to $K_4$ ($N = 4$) together with kernel-checked inverse vertex-split certificates across all intermediate levels $N = 4 \dots 11$, proving that every 11-vertex spherical triangulation matches one of the 1,249 canonical graphs up to vertex permutation.
6. **Degree $\le 6$ Reduction & Global Assembly (`CatalogDegreeTableData.lean`, `GlobalAssembly.lean`, `GlobalAssemblyTriangulated.lean`):**
   Filtering the 1,249 canonical graphs by maximal vertex degree $\le 6$ yields the exact 44-element set `degreeSixIds`, and combining `ExternalBands` ($d \le 0.74$) with `ExteriorReceipts` ($d > 0.74$) closes both global optimality and global uniqueness up to $O(3) \times S_{11}$.

---

## 3. 1-to-1 Specification Table for External Exact Premises (Layer 2 vs. Layer 3)

| Lean Premise | Lean Type / Quantifier | Archived Certificate Data | Layer 2: What `rust-verifier` Verifies | Layer 3: What Python (`Fraction`) + C++17 Replay Verifies |
|---|---|---|---|---|
| `bands` | `RootCover.ExternalBands`: 8 contiguous `Band lo hi` hypotheses covering $d \in [10^{-4}, \frac{37}{50}]$ | `EARLY_ROOT.json`, 5 `pure_*`, 5 `tight_*`, `VERIFIED_ANNULI.json` (3), `REGISTERED_46_69.json` (24), `COVERAGE.json` (6), `STATIONARY.json`, `COMPLETE.json`, `JOINT_BUDGET_V4.json`, `TARGET.json`, `ADOPTED.json`, `FROZEN_FINAL.json` + `.npz` Gram matrices | Exact rational endpoint continuity $\frac{1}{10000} \to \frac{37}{50}$ across 45 sub-shells; outward chart-guard padding $\ge 7 \times 10^{-12}$; disjoint **8,192 / 8,192** exterior half-cell bijection (`3,235 + 715 + 448 + 229 + 97 + 3,468`); SHA-256 pins; reads `lower` / `physical_lower` / `ordinary_E_minus_U > 0` from JSON receipts. | `root_late/dyadic_shell.py`, `price.py`, `early_root/*.py`, `integer_gram.cpp` (`gram_kernel`): rebuilds the 55-pair pullback & degree-6 spherical Bernstein control polynomials, verifies 128-bit integer Cholesky row-sum PSD bounds on $1539 \times 1539$ `Q44` Gram matrices, and recomputes `normalized` / `ordinary_E_minus_U` bit-for-bit. |
| `ext.caps` | `CapChain.PhysicalPrices U`: 14 pair-dot windows covering $m \in [0.5667263, 1)$ (first 7 under `Stationary`, last 7 unconditional) | `cap/CAP_STATIONARY_CHAIN.json`, `cap/CAP_SIX_WINDOWS.json`, prior window receipts | Exact rational seam continuity across all 14 windows ($0.5667263 \to 1$), stationarity flags, SHA-256 pins on `prior_inputs`, and positive `E_minus_U` margin values read from JSON receipts. | Dual/SOS window verifier scripts produce the signed rational lower bounds in `CAP_STATIONARY_CHAIN.json` without trusting floating-point solver status. |
| `ext.ceilings` | `CoveringRadius.PhysicalRows U`: 9 covering-radius windows covering $R_{\text{cov}} \in [51.5^\circ, 180^\circ]$ under pair cap $\frac{283449}{500000}$ | `ceiling/physical/PHYSICAL_CEILING.json`, `ceiling/rest/COVERING_SUFFIX.json` | Exact rational window seam match ($51.5^\circ \to 180^\circ$), stationarity flags on the first 3 windows, and dominance of receipt rational lower bounds read from JSON over the Lean constants. | Exact rationalized covering-radius window evaluation scripts generate the signed window excesses in `PHYSICAL_CEILING.json` and `COVERING_SUFFIX.json`. |
| `ext.degree` | Maximal vertex degree $\le 6$ for every exterior competitive `BoundaryMesh` | `degree7_only/DEGREE_BOUND.json`, `HIGH_DEGREES.json`, `ANGLE_7/8.json`, `RECIP_7/8.json`, `CORE_7/8.json`, `PHYSICAL_7/8.json`, `PENCIL.npz`, `SOLUTION.npz` | Recomputes geometric impossibility of degrees 9 & 10, exhaustive $193^3$ rational grid bounds (`ANGLE_7/8`, `RECIP_7/8`), and exact CSC `PENCIL × dual` dropped-row debits; checks equality and positivity against `paid_minus_decimal_U_exact` and `core` debit read from SHA-pinned JSON receipts (no PSD check in Rust). | Exact conic replay (`literal_dual.py` / `degree7_only` scripts) verifies PSD / SOC cone feasibility of `SOLUTION.npz` against `PENCIL.npz` to establish `paid_minus_decimal_U_exact`. |
| `ext.graphs` | Exclusion of all 44 `Registered.Cell g p` graphs (`g ∈ degreeSixIds`) for competitive $p$ with $d(p, p^\star) > \frac{37}{50}$ | `hull_catalog11_splittrace.json`, `EARLIER27_LEDGER_V3.json`, `GRAPH_WHOLE_STATUS.json`, `G725/G1155_verify.json`, `WHOLE_G726_CLAUDE.json`, `G724_WHOLE_CLAUDE.json`, `FAST_G724_*`, `.npz` & `_PHYSICAL.json` | Verifies 1,249-catalog SHA & 27+17 census bijection; checks SHA-256 pins and positive receipt values (`signed_contradiction`, `min_signed_E_minus_U`, `paid_margin`, piece `value`, `E7` `gap`, and `G724_Q_*_AUDIT` `passed` & `conservative_excess` pinned via `G724_WHOLE_CLAUDE.json`); recomputes `G726`/`G724` automorphisms and full **`Q = 2^{72}` 13-pass spherical propagation, OBBT/B&B tree replay (incl. `sym_ancestors`), and `.npz` `certbox` inclusion** across `G724` (reading leaf `signed_lower` from SHA-matched `_PHYSICAL.json`). | `angle_t2/dispatch.py`, `terminal_replay.py`, `literal_dual.py`, `chord_reprice.py`, `g724_lin_exact.py`, `qroot_replay.py`, and C++17 `angle_t2/t2.cc`: rebuilds unpresolved `Quad4Face18SDP` / `LinRootSDP` CSC pencils, repairs PSD (`LLᵀ` rowwise $\ell_1$ bump) & SOC cones in exact `Fraction` arithmetic, checks `lin_root.ip` row identity & `QROOT` box bindings, and recomputes `signed_lower` / `zero_objective_lower` bit-for-bit from `.npz` duals (no solver called; imports `numpy`, `scipy`, `clarabel`). |

---

## 4. Analytical & Interface Notes

1. **Chart-to-Quotient Radius Registration (`d <= 0.74`):** Each shell certificate pads its radial chart interval outward (by $7 \times 10^{-12}$ on $[0.22, 0.69]$ and $2 \times 10^{-12}$ to $4 \times 10^{-10}$ on $[0.69, 0.74]$) to absorb the exact rational distortion bound between quotient geodesic distance $d(p, p^\star)$ and gauge-slice coordinate norm $\|z\|$.
2. **Linearized Root Separation Row (`lin_root.ip` on `G724` / `G726`):** Outer pieces of `G724` (with `nearest_root_premise: true`) and `Sliver_E8` of `G726` incorporate the certified halfspace $\sum_{i < j} g_{ij} \langle p_i, p_j \rangle \le c_{\text{cut}}$ implied by $d(p, p^\star) \ge 0.740$, with exact rational registration slack $> 5.7556 \times 10^{-5}$ (`linroot/tol11_long_JOIN.json`). For freshly solved `G724` certificates outside the frozen occurrence inventory, `g724_lin_exact.py` borrows the graph-level row definition from a registered `G724` file while still enforcing coefficient-by-coefficient row equality via `terminal_replay.extra_matrix_check` and recording a `_LINBIND.json` sidecar.
3. **`G724` Central & `H08–H12` QROOT Audit Linkage:** `G724_Q_WHOLE_AUDIT.json` and `G724_Q_H08..H12_AUDIT.json` store SHA-256 pointers (`original_physical_receipt`, `original_q`) rather than inline 55-pair box bounds; Layer 2 (`rust-verifier`) pins the audit JSON SHAs against `G724_WHOLE_CLAUDE.json` and checks `passed == true` and `conservative_excess > 0`, while Layer 3 (`qroot_replay.py` + `PIECE_RADIUS.json`) verifies the box-to-receipt chain.
