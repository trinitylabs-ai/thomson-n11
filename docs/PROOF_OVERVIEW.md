# Proof Idea Summary

Any global minimizer `p ∈ (S²)¹¹` exists by compactness, is collision-free, satisfies first-order spherical stationarity (`∇_{S²} E(p) = 0`), and satisfies `E(p) ≤ E(p*) < U` ("competitive configuration"). Let

$$
d(p, p^*) = \min_{B \in O(3),\; \sigma \in S_{11}} \sqrt{\sum_{i=0}^{10} \arccos\bigl(\langle B p_{\sigma(i)}, p_i^* \rangle\bigr)^2}
$$

denote the quotient product-geodesic distance to the reference `C₂ᵥ` configuration `p*`. The proof partitions all competitive configurations at the exact seam `d(p, p*) = 37/50 = 0.74`:

```mermaid
flowchart TD
    A["Competitive Configuration p on (S²)¹¹: Stationary ∧ E(p) ≤ U"] --> B{"Quotient Distance d(p, p*) ≤ 0.74?"}
    B -- "Yes: Physical Core" --> C["Core Basin (d ≤ 4.98999999999×10⁻⁴)<br/>Lean 4 Kernel Proof: Aligns to |z − center| ≤ 47/20000 Cube ⇒ Unique Global Minimizer p* up to O(3)×S₁₁"]
    B -- "Yes: Radial Annulus" --> D["8 Gapless Spherical Shell Bands [10⁻⁴, 0.74]<br/>early · noLocalizer · nearestCopy · annuli · registered · november · bridge · last (cone + 8,192 exterior cells)<br/>Exact Rational Certificates: E(p) ≥ U > E(p*) (Contradiction)"]
    B -- "No: Exterior Regime (d > 0.74)" --> E["Pair-Dot Cap Chain & Covering Radius Ceiling<br/>Stationary + E ≤ U ⇒ max⟨pᵢ,pⱼ⟩ < 0.5667263 ∧ R_cov < 51.50°"]
    E --> F["Track B (Lean 4 Kernel Theorem)<br/>R_cov < 90° ⇒ 0 ∈ int conv(p), Spherical Euler Triangulation (V=11, E=27, F=18)"]
    F --> G["Track A (Lean 4 Kernel Theorem)<br/>Inductive Vertex-Split Completeness ⇒ Isomorphic to 1 of 1,249 Canonical Graphs"]
    G --> H["Max-Degree ≤ 6 (Lean 4 Kernel Theorem)<br/>Link-Angle Bounds Eliminate Degrees 9, 10; Exact Star Certificates Eliminate Degrees 7, 8 ⇒ 44 Graphs Remain"]
    H --> I["44 Delaunay Graph Cells<br/>12 Pure-Geometry Exclusions + 32 Exact Q=2⁷² OBBT/SOS/Farkas Cascades ⇒ Contradiction"]
```

## 1. Near-Root Regime (`d(p, p*) ≤ 0.74`)

* **Unique Core Minimizer & Global Uniqueness Glue (`d ≤ 4.98999999999e-4`):** Formalized directly in Lean 4 ([`RootUnique.lean`](../lean/src/RootUnique.lean), [`N11LocalBasin.lean`](../lean/src/N11LocalBasin.lean), [`ArchiveRoot.lean`](../lean/src/ArchiveRoot.lean), [`GlobalAssemblyTriangulated.lean`](../lean/src/GlobalAssemblyTriangulated.lean)), interval-jet convexity and Newton-Krawczyk contraction isolate a unique stationary root `z*` in the `10⁻¹⁸` core cube, while wide gauge registration (`physicalCore_chart_registration` via `chart_coverage_wide`) maps every `PhysicalCore` configuration via `O(3) × S₁₁` into the `|zⱼ − centerⱼ| ≤ 47/20000` chart cube where strict quadratic growth forces `z = z*` upon energy equality.
* **Eight Continuous Radial Shell Bands (`[1/10000, 37/50]`):** Eight contiguous bands (`early`, `noLocalizer`, `nearestCopy`, `annuli`, `registered`, `november`, `bridge`, and `last`) cover `[0.0001, 0.74]` with outward chart-registration guards exceeding the quotient-to-chart distortion bound, yielding `E(p) ≥ U > E(p*)`. The outermost band `[0.731624375, 0.74]` combines an interior `27.07°` cone certificate with an exact disjoint partition of all **8,192** exterior angular-radial half-cells (`3,235 + 715 + 448 + 229 + 97 + 3,468 = 8,192`).

## 2. Exterior Delaunay Regime (`d(p, p*) > 0.74`)

* **Pair-Dot Cap & Covering Radius (`caps`, `ceilings`):** A 14-window stationary pair-dot price chain proves $\max_{i \ne j} \langle p_i, p_j \rangle < 0.5667263$ and a 9-window covering-radius chain proves `R_cov(p) < 51.50°`.
* **Spherical Convex-Hull Triangulation (`TrackB`, Lean 4 Kernel):** Because `R_cov(p) < 90°`, the origin lies strictly inside `conv{p₀, …, p₁₀}`. Projecting supporting facets to `S²` and fan-triangulating any coplanar polygonal facets via Schlegel projection yields a valid 18-face, 27-edge spherical triangulation (`TrackB.hull_triangulates_competitive`).
* **1,249-Graph Catalog Completeness (`TrackA`, Lean 4 Kernel):** Starting from `K₄` (`N = 4`) and verifying minimum-degree edge contractions / vertex splits across `N = 4 → … → 11`, Lean 4 verifies in-kernel that every 11-vertex spherical triangulation is isomorphic to one of **1,249** cataloged graphs (`catalog_complete`).
* **Degree ≤ 6 Filter (Lean 4 Kernel) & 44-Graph Closure (`graphs`):** `Thomson.Degree78.degree_le_six` ([`lean/src/Deg78/`](../lean/src/Deg78/)) rules out vertices of degree `≥ 7` inside the kernel (degrees 9, 10 by link-angle bounds; degrees 7, 8 by exact rational SDP dual star certificates showing `E > U`), leaving exactly **44** candidate graphs (`27` earlier + `17` active). Twelve graphs are infeasible by pure spherical geometry; the remaining 32 graphs (culminating in the 4-automorphism graph `G724` and 2-automorphism graph `G726`) are closed via `Q = 2^72` spherical triangle/tetrahedron dot propagation, OBBT tightening, Farkas certificates, and exact rational dual energy certificates (`E > U`).
