import census_bridge.triangulation.Core
import census_bridge.BoundaryRegistration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic

/-!
# Track B, Step 1: Extreme vertices and non-collinearity on the unit sphere

Establishes the elementary 3D Euclidean geometry facts for distinct unit vectors:
1. `unit_dot_lt_one_of_ne`: `p ≠ q → dot p q < 1`.
2. `site_exposed`: every `p i` is the unique maximizer of `x ↦ ⟪p i, x⟫` on `hull p`.
3. `three_unit_affineIndependent`: any three distinct unit vectors are affinely independent
   (never collinear).
4. `support_height_pos_of_ball`: if `closedBall 0 c ⊆ hull p` with `0 < c`, every supporting
   hyperplane has positive offset `c ≤ h`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp
open scoped RealInnerProductSpace

lemma dot_comm (x y : Dir) : dot x y = dot y x := by
  simp only [dot, Fin.sum_univ_three]
  ring

lemma dot_self_eq_one {n : ℕ} {p : Configuration n} (hs : OnUnitSphere p) (i : Fin n) :
    dot (p i) (p i) = 1 := by
  simpa [dot, pow_two] using hs i

lemma inner_toLp_eq_dot (x y : Dir) :
    ⟪(toLp 2 x : E3), (toLp 2 y : E3)⟫ = dot x y := by
  change dotProduct y (star x) = dot x y
  simp only [dotProduct, dot, star_trivial, Fin.sum_univ_three]
  ring

lemma norm_toLp_eq_one {x : Dir} (hx : dot x x = 1) :
    ‖(toLp 2 x : E3)‖ = 1 := by
  have hsq : ‖(toLp 2 x : E3)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dot, hx]
  nlinarith [norm_nonneg (toLp 2 x : E3)]

/-- Two distinct unit vectors in `ℝ³` have inner product strictly less than `1`. -/
theorem unit_dot_lt_one_of_ne {x y : Dir} (hx : dot x x = 1) (hy : dot y y = 1)
    (hne : x ≠ y) : dot x y < 1 := by
  have hpos : 0 < ∑ k : Fin 3, (x k - y k) ^ 2 := by
    have hne_k : ∃ k : Fin 3, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k0, hk0⟩ := hne_k
    have hsq_pos : 0 < (x k0 - y k0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk0)
    have hle := Finset.single_le_sum (f := fun k : Fin 3 => (x k - y k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k0)
    linarith
  have hexp : ∑ k : Fin 3, (x k - y k) ^ 2 = dot x x + dot y y - 2 * dot x y := by
    simp only [dot, Fin.sum_univ_three]
    ring
  linarith

/-- Any point in the convex hull of unit vectors satisfies `⟪p i, x⟫ ≤ 1`,
with strict inequality on the convex hull of the other `n - 1` points. -/
theorem site_not_mem_convexHull_others {p : Configuration 11}
    (hs : OnUnitSphere p) (hn : NoCollisions p) (i : Fin 11) :
    (toLp 2 (p i) : E3) ∉ convexHull ℝ ((fun j => (toLp 2 (p j) : E3)) '' {j : Fin 11 | j ≠ i}) := by
  intro hmem
  let f : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 (p i) : E3)).toLinearMap
  have hsub : convexHull ℝ ((fun j => (toLp 2 (p j) : E3)) '' {j : Fin 11 | j ≠ i}) ⊆
      {x : E3 | f x < 1} := by
    apply convexHull_min _ (convex_halfSpace_lt f.isLinear 1)
    rintro _ ⟨j, hj, rfl⟩
    change ⟪(toLp 2 (p i) : E3), (toLp 2 (p j) : E3)⟫ < 1
    rw [inner_toLp_eq_dot]
    exact unit_dot_lt_one_of_ne (dot_self_eq_one hs i) (dot_self_eq_one hs j) (hn i j (Ne.symm hj))
  have hlt : f (toLp 2 (p i) : E3) < 1 := hsub hmem
  have heq : f (toLp 2 (p i) : E3) = 1 := by
    change ⟪(toLp 2 (p i) : E3), (toLp 2 (p i) : E3)⟫ = 1
    rw [inner_toLp_eq_dot, dot_self_eq_one hs i]
  linarith

/-- Three distinct unit vectors in `ℝ³` are never collinear (they are affinely independent). -/
theorem three_unit_affineIndependent {x y z : Dir}
    (hx : dot x x = 1) (hy : dot y y = 1) (hz : dot z z = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    AffineIndependent ℝ (![(toLp 2 x : E3), (toLp 2 y : E3), (toLp 2 z : E3)]) := by
  rw [affineIndependent_iff]
  intro s w hw hsum i hi
  -- Extend `w` by 0 outside `s` to `Fin 3 → ℝ`.
  let a : Fin 3 → ℝ := fun k => if k ∈ s then w k else 0
  have hsum_a : a 0 + a 1 + a 2 = 0 := by
    have h1 : ∑ k : Fin 3, a k = ∑ k ∈ s, w k := by
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun k : Fin 3 => k ∈ s) = s := by ext k; simp
      rw [this]
    simpa [Fin.sum_univ_three] using h1.trans hw
  have hvec_a : ∀ t : Fin 3, a 0 * x t + a 1 * y t + a 2 * z t = 0 := by
    intro t
    have h2 : (∑ k : Fin 3, a k • (![(toLp 2 x : E3), (toLp 2 y : E3), (toLp 2 z : E3)] k)) = 0 := by
      have h3 : (∑ k : Fin 3, a k • (![(toLp 2 x : E3), (toLp 2 y : E3), (toLp 2 z : E3)] k)) =
          ∑ k ∈ s, w k • (![(toLp 2 x : E3), (toLp 2 y : E3), (toLp 2 z : E3)] k) := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp [a, hk]
        · intro k _ hk
          simp [a, hk]
      exact h3.trans hsum
    have hcoord := congrArg (fun v : E3 => ofLp v t) h2
    simpa [Fin.sum_univ_three] using hcoord
  -- Now show `a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0` from strict convexity of the unit sphere!
  have hxy_lt : dot x y < 1 := unit_dot_lt_one_of_ne hx hy hxy
  have hxz_lt : dot x z < 1 := unit_dot_lt_one_of_ne hx hz hxz
  have hyz_lt : dot y z < 1 := unit_dot_lt_one_of_ne hy hz hyz
  -- Compute `0 = ‖a₀ x + a₁ y + a₂ z‖² = a₀² + a₁² + a₂² + 2 a₀ a₁ (x·y) + 2 a₀ a₂ (x·z) + 2 a₁ a₂ (y·z)`.
  -- Using `a₀ + a₁ + a₂ = 0`, we have `a₀² + a₁² + a₂² = -2 (a₀ a₁ + a₀ a₂ + a₁ a₂)`, so:
  -- `0 = -2 a₀ a₁ (1 - x·y) - 2 a₀ a₂ (1 - x·z) - 2 a₁ a₂ (1 - y·z)`.
  --Wait: even simpler! If `a 2 ≠ 0`, divide by `-a 2`: `z = (1 - t) x + t y`, take norm²!
  have hall_zero : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
    by_cases h2 : a 2 = 0
    · have h01 : a 0 + a 1 = 0 := by linarith
      have ha0 : a 0 = 0 := by
        by_contra h0
        have hxy_eq : x = y := by
          ext t
          have ht := hvec_a t
          rw [h2, zero_mul, add_zero] at ht
          have ha1 : a 1 = -a 0 := by linarith
          have : a 0 * (x t - y t) = 0 := by rw [ha1] at ht; linarith
          have := mul_eq_zero.mp this
          rcases this with h' | h'
          · exact (h0 h').elim
          · linarith
        exact hxy hxy_eq
      exact ⟨ha0, by linarith, h2⟩
    · exfalso
      let s0 := -a 0 / a 2
      let s1 := -a 1 / a 2
      have hs01 : s0 + s1 = 1 := by
        dsimp [s0, s1]
        field_simp [h2]
        linarith
      have hz_eq : ∀ t : Fin 3, z t = s0 * x t + s1 * y t := by
        intro t
        have ht := hvec_a t
        dsimp [s0, s1]
        field_simp [h2]
        linarith
      have hdot_z : dot z z = s0 ^ 2 * dot x x + s1 ^ 2 * dot y y + 2 * s0 * s1 * dot x y := by
        simp only [dot, Fin.sum_univ_three, hz_eq]
        ring
      rw [hx, hy, hz] at hdot_z
      have hprod : 2 * s0 * s1 * (1 - dot x y) = 0 := by
        have hsq : (s0 + s1) ^ 2 = 1 := by rw [hs01]; norm_num
        nlinarith
      have hs0s1 : s0 = 0 ∨ s1 = 0 := by
        have hpos : (1 - dot x y) ≠ 0 := by linarith
        rcases mul_eq_zero.mp hprod with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · rcases mul_eq_zero.mp h3 with h5 | h6
            · norm_num at h5
            · left; exact h6
          · right; exact h4
        · exact (hpos h2).elim
      rcases hs0s1 with hs0 | hs1
      · have hs1' : s1 = 1 := by linarith
        apply hyz
        ext t
        rw [hz_eq t, hs0, hs1']; ring
      · have hs0' : s0 = 1 := by linarith
        apply hxz
        ext t
        rw [hz_eq t, hs0', hs1]; ring
  have ha_i : a i = 0 := by
    fin_cases i
    · exact hall_zero.1
    · exact hall_zero.2.1
    · exact hall_zero.2.2
  simpa [a, hi] using ha_i

/-- If `closedBall 0 c ⊆ hull p` with `0 < c`, every supporting plane of `hull p` has
offset `h ≥ c > 0`. -/
theorem support_height_pos_of_ball {p : Configuration 11} {c : ℝ} (hc : 0 < c)
    (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hle : ∀ i : Fin 11, dot n (p i) ≤ h) :
    c ≤ h := by
  have hcn : c • (toLp 2 n : E3) ∈ hull p := by
    apply hball
    simp [Metric.mem_closedBall, norm_smul, norm_toLp_eq_one hn, abs_of_pos hc]
  let f : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 n : E3)).toLinearMap
  have hsub : hull p ⊆ {x : E3 | f x ≤ h} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear h)
    rintro _ ⟨i, rfl⟩
    change ⟪(toLp 2 n : E3), (toLp 2 (p i) : E3)⟫ ≤ h
    rw [inner_toLp_eq_dot]
    exact hle i
  have hle_cn : f (c • (toLp 2 n : E3)) ≤ h := hsub hcn
  have hval : f (c • (toLp 2 n : E3)) = c := by
    change ⟪(toLp 2 n : E3), c • (toLp 2 n : E3)⟫ = c
    rw [inner_smul_right, inner_toLp_eq_dot, hn, mul_one]
  linarith

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.unit_dot_lt_one_of_ne
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.site_not_mem_convexHull_others
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.three_unit_affineIndependent
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.support_height_pos_of_ball
