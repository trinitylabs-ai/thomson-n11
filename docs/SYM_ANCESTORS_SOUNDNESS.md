# Soundness of Ancestor Symmetry-Restoring Tightening (`sym_ancestors`) on `G724`

This document records the mathematical soundness proof and exact audit scope for the preorder ancestor symmetry-restoring rule (`sym_ancestors`) used in the `G724` and `G725` branch-and-bound certificates and checked at `Q = 2^72` by [`rust-verifier/src/graphs_all.rs`](../rust-verifier/src/graphs_all.rs) (`replay_fast_tree`).

(`sym_closed` is implemented in the verifier state machine but closes **`0`** leaves across all `v1.0.0` and `v1.1.0` trees, so only `sym_ancestors` participates in the frozen proofs. In `v1.1.0`, multi-depth `sym_ancestors` with twin-split symmetry restoration is active across `G724` `CaseA_H01_E7_lo_best` (`4` stages), `CaseA_H02_E2_lo_rv` (`5` stages), `CaseA_H05_E0_lo_v2` (`7` stages), and `Sliver_E8_v2` (`7` stages), plus `G725` `Case_A_v2sb` (`2` stages); Section 1 below preserves the original `v1.0.0` 7-stage baseline table, and Theorem 1 in Section 3 proves soundness at arbitrary tree depth and for any `Aut(G)`-invariant competitive graph domain.)

---

## 1. Exact Scope in the `v1.0.0` Baseline Certificates (Extended in `v1.1.0` to 23 `G724` + 2 `G725` Stages)

Across all 44 Delaunay graphs and all 15 pieces of `G724`, `sym_ancestors` appears in **exactly 7 stages**, restricted to two `Case_A` pieces, and every single stage cites the piece root `""` as its ancestor:

| Piece | Node Path | Stage | Ancestor | Root Split Pair & Exact Threshold `v` | `Stab(Z_root)` | Pairs Gated `t ≥ v` | `box_after` SHA |
|---|---|---|---|---|---|---|---|
| `CaseA_H01_E7_lo` | `RRR` | `S0` | `""` | `(0, 7)`, `v = -3387640497846719382399 / 2^73` (`≈ -0.358680`) | `{id, σ₁}` | `(0, 7)`, `(2, 9)` | `219c4ba0d371` |
| `CaseA_H01_E7_lo` | `RRLR` | `S0` | `""` | same | `{id, σ₁}` | `(0, 7)`, `(2, 9)` | `eeaf888287df` |
| `CaseA_H01_E7_lo` | `RRLLRRL` | `S2` | `""` | same | `{id, σ₁}` | `(0, 7)`, `(2, 9)` | `610d0e08019c` |
| `CaseA_H01_E7_lo` | `RRLLRRR` | `S0` | `""` | same | `{id, σ₁}` | `(0, 7)`, `(2, 9)` | `e3f1ace7dcac` |
| `CaseA_H02_E2_lo` | `RLRRRRR` | `S0` | `""` | `(2, 9)`, `v = -762128929200029517731 / 2^71` (`≈ -0.322774`) | `{id, σ₂}` | `(2, 9)`, `(3, 9)` | `6c0503e41d66` |
| `CaseA_H02_E2_lo` | `RLRRRRLRL` | `S1` | `""` | same | `{id, σ₂}` | `(2, 9)`, `(3, 9)` | `232ec0e3726f` |
| `CaseA_H02_E2_lo` | `RLRRRRLRR` | `S0` | `""` | same | `{id, σ₂}` | `(2, 9)`, `(3, 9)` | `c9e05895d660` |

The full automorphism group `Aut(G724)` has order 4 (`{id, σ₂, σ₁, σ₁σ₂}`):
* `σ₁ = [9, 10, 7, 8, 4, 5, 6, 2, 3, 0, 1] = (0 9)(1 10)(2 7)(3 8)`
* `σ₂ = [0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10] = (2 3)(5 6)(7 8)`

On the exact `Q = 2^72` root split box `Z_root` (computed after the root node's two OBBT stages):
* For `CaseA_H01_E7_lo` (`boxsha(Z_root) = 84999d747db2`), `Stab(Z_root) = {id, σ₁}`, where `σ₁` exchanges `(0, 7) ↔ (2, 9)`.
* For `CaseA_H02_E2_lo` (`boxsha(Z_root) = 62655bbc5d08`), `Stab(Z_root) = {id, σ₂}`, where `σ₂` exchanges `(2, 9) ↔ (3, 9)`.

All 7 stages strictly shrink a non-empty box into a non-empty sub-box (none closes a leaf directly).

---

## 2. Verifier Transition Rule

In [`rust-verifier/src/graphs_all.rs`](../rust-verifier/src/graphs_all.rs) (`replay_g724_fast_tree`) and [`rust-verifier/src/angle_boxes.rs`](../rust-verifier/src/angle_boxes.rs):

1. At any internal node `anc` with post-OBBT box `Z_anc`, a binary split on pair `p` at rational value `v` produces `L = gate(Z_anc, p, 'L', v)` and `R = gate(Z_anc, p, 'R', v)`.
2. The verifier walks `L` first. **Only if `walk(anc + "L", L)` returns `true` (completely closed)** does the verifier insert `(Z_anc, p, v)` into `closed_left_splits[anc]`, and it removes `closed_left_splits[anc]` immediately after `walk(anc + "R", R)` returns.
3. A `sym_ancestors` stage at a descendant node `path` may cite `anc` only if `path` begins with `anc + "R"` and `anc` is currently present in `closed_left_splits`.
4. The verifier computes `Stab(Z_anc) = {g ∈ Aut(G724) : box_invariant(Z_anc, g)}` by exact equality of all 55 `Q = 2^72` integer interval pairs, and replaces the current box `X` by `gate(X, g(p), 'R', v)` for each `g(p)` in the `Stab(Z_anc)`-orbit of `p`.

---

## 3. Theorem and Proof

Let `x = (x_0, …, x_10) ∈ (S²)¹¹` have pairwise inner products `t_{ij}(x) = ⟨x_i, x_j⟩`. For any permutation `g ∈ S₁₁`, define `(x · g)_i = x_{g(i)}`, so `t_{ij}(x · g) = t_{g(i), g(j)}(x)`. A `Q = 2^72` box `Z` is a product of 55 closed rational intervals `[a_e / 2^72, b_e / 2^72]`, and we write `x ∈ Z` when `t(x) ∈ Z`.

Let `S` denote the whole-graph competitive exterior domain for `G724`:
* `x ∈ (S²)¹¹`, collision-free, `Stationary(x)`, `E(x) ≤ U`,
* `max_{i ≠ j} t_{ij}(x) ≤ 283449 / 500000` and `R_cov(x) ≤ 51.5°`,
* `physical x (faces 724)` (supporting convex-hull face complex matching the labeled 18-face list of `G724`), and
* quotient product-geodesic distance `d(x, p*) ≥ 37/50 = 0.74` (minimized over all `O(3) × S₁₁`).

### Lemma 1 (`S` is `Aut(G724)`-invariant)
For every `g ∈ Aut(G724)`, `x ∈ S ⟺ x · g ∈ S`.

*Proof.* Unit-sphere membership, collision avoidance, spherical stationarity, Coulomb energy `E`, maximum pair dot, covering radius `R_cov`, and `d(·, p*)` (which minimizes over all `O(3) × S₁₁` poses) are invariant under arbitrary `S₁₁` relabelings. For the labeled hull-face predicate `physical x (faces 724)`, every `g ∈ Aut(G724)` maps each 3-vertex face in `faces 724` to a face in `faces 724` up to an internal corner permutation `τ ∈ S₃` (covering both orientation-preserving and reflection automorphisms such as `σ₂`); by the Lean 4 theorem `FaceRelabel.physical_transport` ([`lean/src/census_bridge/FaceRelabel.lean`](../lean/src/census_bridge/FaceRelabel.lean)), `physical x (faces 724)` transports to `physical (x · g) (faces 724)`. ∎

*(Remark on `lin_root.ip` certificates inside `L`):* Certificates in `Case_A` pieces use the fixed labeled linear inequality `lin_root.ip` (`∑_{i<j} g_{ij} t_{ij}(x) ≤ c_cut`). Because `d(x, p*) ≥ 0.74` bounds the distance from `x` to **every** `O(3) × S₁₁` pose of `p*` simultaneously, this linear inequality holds universally for **all** `x ∈ S` without any symmetry-breaking gauge choice on `x`. Hence `L` being closed establishes `S ∩ L = ∅` for the full `Aut(G724)`-invariant set `S`, even though the row coefficients `g_{ij}` themselves are not `Aut(G724)`-invariant.

### Lemma 2 (Outward gating and propagation preserve `S`)
`gate(Z, q, 'L', v)` intersects `Z` with `[-1, ceil(v · 2^72) / 2^72]` on pair `q`, and `gate(Z, q, 'R', v)` intersects `Z` with `[floor(v · 2^72) / 2^72, 1]` on pair `q`, followed by 13-pass outward `Q = 2^72` spherical triangle/face interval propagation. Both outward rounding (`endpoints`) and spherical propagation retain all points of `S`, so:
* `S ∩ Z ∩ {t_q ≤ v} ⊆ S ∩ gate(Z, q, 'L', v)`
* `S ∩ Z ∩ {t_q ≥ v} ⊆ S ∩ gate(Z, q, 'R', v)`

### Lemma 3 (Monotonicity along subtrees)
Every node operation (OBBT tightening, split gating, `sym_ancestors` gating, and spherical propagation) returns a sub-box of its input, so every box `X` reached inside the `R` subtree of an ancestor split box `Z` satisfies `X ⊆ Z`.

### Theorem (Soundness of `sym_ancestors`)
Suppose an ancestor node has post-OBBT split box `Z`, split pair `p`, and threshold `v`, and suppose its `L` subtree is closed (`S ∩ gate(Z, p, 'L', v) = ∅`). Then for every `g ∈ Stab(Z)` and every descendant box `X` inside its `R` subtree,

$$
S \cap X \cap \{x : t_{g(p)}(x) < v\} = \emptyset,
$$

and replacing `X` by `gate(X, g(p), 'R', v)` removes no point of `S ∩ X`.

*Proof.* By Lemma 2, `S ∩ Z ∩ {t_p ≤ v} ⊆ S ∩ gate(Z, p, 'L', v) = ∅`. Let `x ∈ S ∩ X` and suppose toward contradiction that `t_{g(p)}(x) < v`. By Lemma 3, `x ∈ Z`. Set `y = x · g`. Then:
1. `y ∈ S` by Lemma 1 (`g ∈ Stab(Z) ⊆ Aut(G724)`),
2. for every pair `e = (i, j)`, `t_e(y) = t_{g(e)}(x) ∈ Z_{g(e)} = Z_e` because `x ∈ Z` and `g ∈ Stab(Z)`, so `y ∈ Z`, and
3. `t_p(y) = t_{g(p)}(x) < v`.

Hence `y ∈ S ∩ Z ∩ {t_p ≤ v} = ∅`, a contradiction. Therefore every `x ∈ S ∩ X` satisfies `t_{g(p)}(x) ≥ v`, and by Lemma 2, `S ∩ X ⊆ gate(X, g(p), 'R', v)`. Finally, because `anc` can only be cited during the traversal of `anc`'s `R` subtree after `anc`'s `L` subtree has completely closed, the dependency relation is strictly ordered by depth-first preorder and free of circularity. ∎
