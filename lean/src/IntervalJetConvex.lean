import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Chebyshev
import LocalTaylor
import IntervalJetRoot

/-!
# From third-derivative bounds to quadratic growth (convexity step)

Generic analysis, no data.  The route is Codex's (broad 332):

* `cong_variation`: along a segment from the center, each entry of the
  congruence `Uᵀ Hess U` moves by at most `r · Σ_k W_k`, where `W_k` bounds
  `Uᵀ (∂_k Hess) U` on the cube (mean value theorem);
* `gershgorin`: a symmetric matrix with row margins `≥ μ` has quadratic form
  `≥ μ |w|²`;
* `quad_change`, `norm_change`: the change of variables `u = U w`;
* `growth_of_hessian_lower`: a uniform lower bound for the Hessian quadratic
  form on a cube gives `E(z) ≥ E(z*) + k |z - z*|²` around a critical point
  (`Thomson.scalar_taylor_lower_bound`).

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section
open Finset

/-! ### Sum rearrangements -/

theorem sum3_rearrange (N : ℕ) (A B w : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ range N, A a * ∑ b ∈ range N, B b * ∑ k ∈ range N, T a b k * w k
      = ∑ k ∈ range N, w k * ∑ a ∈ range N, A a * ∑ b ∈ range N, B b * T a b k := by
  have inner : ∀ a, ∑ b ∈ range N, B b * ∑ k ∈ range N, T a b k * w k
      = ∑ k ∈ range N, w k * ∑ b ∈ range N, B b * T a b k := by
    intro a
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ => by ring))
  calc ∑ a ∈ range N, A a * ∑ b ∈ range N, B b * ∑ k ∈ range N, T a b k * w k
      = ∑ a ∈ range N, A a * ∑ k ∈ range N, w k * ∑ b ∈ range N, B b * T a b k :=
        Finset.sum_congr rfl (fun a _ => by rw [inner a])
    _ = ∑ a ∈ range N, ∑ k ∈ range N, w k * (A a * ∑ b ∈ range N, B b * T a b k) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k ∈ range N, ∑ a ∈ range N, w k * (A a * ∑ b ∈ range N, B b * T a b k) :=
        Finset.sum_comm
    _ = ∑ k ∈ range N, w k * ∑ a ∈ range N, A a * ∑ b ∈ range N, B b * T a b k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]

/-- Linearity swap: `Σ_b (Σ_j A_bj w_j) x_b = Σ_j w_j Σ_b A_bj x_b`. -/
theorem lin_swap (N : ℕ) (A : ℕ → ℕ → ℝ) (w x : ℕ → ℝ) :
    ∑ b ∈ range N, (∑ j ∈ range N, A b j * w j) * x b
      = ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * x b := by
  calc ∑ b ∈ range N, (∑ j ∈ range N, A b j * w j) * x b
      = ∑ b ∈ range N, ∑ j ∈ range N, A b j * w j * x b := by
        simp only [Finset.sum_mul]
    _ = ∑ j ∈ range N, ∑ b ∈ range N, A b j * w j * x b := Finset.sum_comm
    _ = ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * x b := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)

/-- The quadratic form of `H` at `u = A w` is the quadratic form of `Aᵀ H A` at `w`. -/
theorem quad_change (N : ℕ) (H A : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    ∑ a ∈ range N, ∑ b ∈ range N,
        H a b * (∑ i ∈ range N, A a i * w i) * (∑ j ∈ range N, A b j * w j)
      = ∑ i ∈ range N, ∑ j ∈ range N,
        (∑ a ∈ range N, A a i * ∑ b ∈ range N, A b j * H a b) * w i * w j := by
  have s1 : ∀ a, ∑ b ∈ range N,
      H a b * (∑ i ∈ range N, A a i * w i) * (∑ j ∈ range N, A b j * w j)
      = (∑ i ∈ range N, A a i * w i) * ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * H a b := by
    intro a
    rw [← lin_swap N A w (fun b => H a b), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  have s2 : ∑ a ∈ range N,
      (∑ i ∈ range N, A a i * w i) * ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * H a b
      = ∑ i ∈ range N, w i * ∑ a ∈ range N,
          A a i * ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * H a b :=
    lin_swap N A w (fun a => ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * H a b)
  have s3 : ∀ i, w i * ∑ a ∈ range N,
      A a i * ∑ j ∈ range N, w j * ∑ b ∈ range N, A b j * H a b
      = ∑ j ∈ range N, (∑ a ∈ range N, A a i * ∑ b ∈ range N, A b j * H a b) * w i * w j := by
    intro i
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => by ring)))
  rw [Finset.sum_congr rfl (fun a _ => s1 a), s2]
  exact Finset.sum_congr rfl (fun i _ => s3 i)

/-- Cauchy–Schwarz for `u = A w`. -/
theorem norm_change (N : ℕ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    ∑ a ∈ range N, (∑ i ∈ range N, A a i * w i) ^ 2
      ≤ (∑ a ∈ range N, ∑ i ∈ range N, (A a i) ^ 2) * ∑ i ∈ range N, (w i) ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-! ### Diagonal dominance -/

theorem offdiag_term (m a b : ℝ) : -(|m| * (a ^ 2 + b ^ 2) / 2) ≤ m * a * b := by
  rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    nlinarith [sq_nonneg (a + b)]
  · rw [h]
    nlinarith [sq_nonneg (a - b)]

/-- Gershgorin for the quadratic form of a symmetric matrix. -/
theorem gershgorin (N : ℕ) (M : ℕ → ℕ → ℝ) (μ : ℝ) (hsym : ∀ i j, M i j = M j i)
    (hdom : ∀ i, i < N → μ + ∑ j ∈ range N, (if j = i then (0 : ℝ) else |M i j|) ≤ M i i)
    (w : ℕ → ℝ) :
    μ * ∑ i ∈ range N, (w i) ^ 2 ≤ ∑ i ∈ range N, ∑ j ∈ range N, M i j * w i * w j := by
  set od : ℕ → ℕ → ℝ := fun i j => if j = i then (0 : ℝ) else |M i j| with hod
  set Rs : ℕ → ℝ := fun i => ∑ j ∈ range N, od i j with hRs
  have hodsym : ∀ i j, od i j = od j i := by
    intro i j
    simp only [hod]
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), hsym i j]
  have hA : ∀ i, ∀ j ∈ range N,
      (if j = i then M i i * (w i) ^ 2 else 0) - od i j * ((w i) ^ 2 + (w j) ^ 2) / 2
        ≤ M i j * w i * w j := by
    intro i j _
    simp only [hod]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, h]
      nlinarith
    · rw [if_neg h, if_neg h]
      have := offdiag_term (M i j) (w i) (w j)
      linarith
  have hrow : ∀ i ∈ range N,
      M i i * (w i) ^ 2 - (w i) ^ 2 * Rs i / 2 - (∑ j ∈ range N, od i j * (w j) ^ 2) / 2
        ≤ ∑ j ∈ range N, M i j * w i * w j := by
    intro i hi
    have h1 := Finset.sum_le_sum (hA i)
    have e1 : ∑ j ∈ range N, od i j * ((w i) ^ 2 + (w j) ^ 2) / 2
        = (w i) ^ 2 * Rs i / 2 + (∑ j ∈ range N, od i j * (w j) ^ 2) / 2 := by
      simp only [hRs]
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hi, e1] at h1
    linarith
  have hswap : ∑ i ∈ range N, ∑ j ∈ range N, od i j * (w j) ^ 2
      = ∑ i ∈ range N, (w i) ^ 2 * Rs i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hRs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hodsym i j]; ring)
  have e2 : ∑ i ∈ range N,
      (M i i * (w i) ^ 2 - (w i) ^ 2 * Rs i / 2 - (∑ j ∈ range N, od i j * (w j) ^ 2) / 2)
      = ∑ i ∈ range N, (M i i - Rs i) * (w i) ^ 2 := by
    have e3 : ∑ i ∈ range N,
        (M i i * (w i) ^ 2 - (w i) ^ 2 * Rs i / 2 - (∑ j ∈ range N, od i j * (w j) ^ 2) / 2)
        = ∑ i ∈ range N, M i i * (w i) ^ 2 - (∑ i ∈ range N, (w i) ^ 2 * Rs i) / 2
          - (∑ i ∈ range N, ∑ j ∈ range N, od i j * (w j) ^ 2) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
    have e4 : ∑ i ∈ range N, (M i i - Rs i) * (w i) ^ 2
        = ∑ i ∈ range N, M i i * (w i) ^ 2 - ∑ i ∈ range N, (w i) ^ 2 * Rs i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e3, e4, hswap]
    ring
  calc μ * ∑ i ∈ range N, (w i) ^ 2 = ∑ i ∈ range N, μ * (w i) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ range N, (M i i - Rs i) * (w i) ^ 2 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have := hdom i (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_right (by simp only [hRs, hod]; linarith) (sq_nonneg _)
    _ = _ := e2.symm
    _ ≤ _ := Finset.sum_le_sum hrow

/-! ### Variation of the congruence along a segment -/

theorem cong_variation {N : ℕ} (E : SJ) (U : List (List Int)) (c : Fin N → ℝ) (r : ℝ)
    (W : ℕ → ℕ → ℕ → ℝ)
    (hex : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → E.Exact N (ext z))
    (hW : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → ∀ k, k < N → ∀ i j, i < N → j < N →
      |congR N U (fun a b => E.t (ext z) a b k) i j| ≤ W k i j)
    (z : Fin N → ℝ) (hz : z ∈ ThomsonBoxRoot.closedCube c r)
    (hc : c ∈ ThomsonBoxRoot.closedCube c r) (i j : ℕ) (hi : i < N) (hj : j < N) :
    |congR N U (E.h (ext z)) i j - congR N U (E.h (ext c)) i j|
      ≤ r * ∑ k ∈ range N, W k i j := by
  let φ : ℝ → ℝ := fun s => congR N U (E.h (ext (c + s • (z - c)))) i j
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (∑ a ∈ range N, matR U a i * ∑ b ∈ range N, matR U b j *
        ∑ k ∈ range N, E.t (ext (c + s • (z - c))) a b k * ext (z - c) k) (Set.Icc 0 1) s := by
    intro s hs
    have hzs := cube_segment hz hc hs.1 hs.2
    have hab : ∀ a b, HasDerivAt (fun s : ℝ => E.h (ext (c + s • (z - c))) a b)
        (∑ k ∈ range N, E.t (ext (c + s • (z - c))) a b k * ext (z - c) k) s := by
      intro a b
      exact shift_deriv (G := fun w => E.h w a b) c (z - c) s _
        ((hex _ hzs).2.2 (ext (z - c)) a b)
    have hin : ∀ a, HasDerivAt
        (fun s : ℝ => ∑ b ∈ range N, matR U b j * E.h (ext (c + s • (z - c))) a b)
        (∑ b ∈ range N, matR U b j *
          ∑ k ∈ range N, E.t (ext (c + s • (z - c))) a b k * ext (z - c) k) s := by
      intro a
      have hsum := HasDerivAt.sum (u := range N)
        (fun b _ => (hab a b).const_mul (matR U b j))
      convert hsum using 1
      funext s'
      simp
    have hout := HasDerivAt.sum (u := range N)
      (fun a _ => (hin a).const_mul (matR U a i))
    have hfin : HasDerivAt φ
        (∑ a ∈ range N, matR U a i * ∑ b ∈ range N, matR U b j *
          ∑ k ∈ range N, E.t (ext (c + s • (z - c))) a b k * ext (z - c) k) s := by
      convert hout using 1
      funext s'
      simp [φ, congR]
    exact hfin.hasDerivWithinAt
  have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ a ∈ range N, matR U a i * ∑ b ∈ range N, matR U b j *
        ∑ k ∈ range N, E.t (ext (c + s • (z - c))) a b k * ext (z - c) k‖
        ≤ r * ∑ k ∈ range N, W k i j := by
    intro s hs
    have hzs := cube_segment hz hc hs.1 hs.2
    rw [sum3_rearrange, Real.norm_eq_abs, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k hk => ?_))
    have hk' := Finset.mem_range.mp hk
    have hu : |ext (z - c) k| ≤ r := by
      have := hz ⟨k, hk'⟩
      simpa [ext, hk'] using this
    have hw := hW _ hzs k hk' i j hi hj
    rw [abs_mul]
    exact mul_le_mul hu hw (abs_nonneg _) (le_trans (abs_nonneg _) hu)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hb (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e1 : φ 1 = congR N U (E.h (ext z)) i j := by
    have : c + (1 : ℝ) • (z - c) = z := by
      funext k
      simp
    simp only [φ, this]
  have e0 : φ 0 = congR N U (E.h (ext c)) i j := by
    have : c + (0 : ℝ) • (z - c) = c := by
      funext k
      simp
    simp only [φ, this]
  rw [e1, e0, Real.norm_eq_abs] at hmv
  simpa using hmv

/-! ### Quadratic growth around a critical point -/

theorem growth_of_hessian_lower {N : ℕ} (E : SJ) (c : Fin N → ℝ) (r k : ℝ)
    (hex : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → E.Exact N (ext z))
    (hpos : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → ∀ u : Fin N → ℝ,
      2 * k * ∑ i : Fin N, (u i) ^ 2 ≤ ∑ i : Fin N, (∑ j : Fin N, E.h (ext z) i j * u j) * u i)
    (zs z : Fin N → ℝ) (hzs : zs ∈ ThomsonBoxRoot.closedCube c r)
    (hz : z ∈ ThomsonBoxRoot.closedCube c r) (hcrit : ∀ i : Fin N, E.g (ext zs) i = 0) :
    E.v (ext zs) + k * ∑ i : Fin N, (z i - zs i) ^ 2 ≤ E.v (ext z) := by
  let f : ℝ → ℝ := fun s => E.v (ext (zs + s • (z - zs)))
  let g : ℝ → ℝ := fun s => ∑ i : Fin N, E.g (ext (zs + s • (z - zs))) i * (z - zs) i
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, zs + s • (z - zs) ∈ ThomsonBoxRoot.closedCube c r :=
    fun s hs => cube_segment hz hzs hs.1 hs.2
  have hfd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g s) s := by
    intro s hs
    have h := shift_deriv (G := E.v) zs (z - zs) s _ ((hex _ (hseg s hs)).1 (ext (z - zs)))
    rw [sum_range_ext] at h
    exact h
  have hgd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (∑ i : Fin N, (∑ j : Fin N, E.h (ext (zs + s • (z - zs))) i j * (z - zs) j) * (z - zs) i)
      s := by
    intro s hs
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun s : ℝ => E.g (ext (zs + s • (z - zs))) i * (z - zs) i)
          ((∑ j : Fin N, E.h (ext (zs + s • (z - zs))) i j * (z - zs) j) * (z - zs) i) s := by
      intro i _
      have h := shift_deriv (G := fun w => E.g w i) zs (z - zs) s _
        ((hex _ (hseg s hs)).2.1 (ext (z - zs)) i)
      rw [sum_range_ext] at h
      exact h.mul_const ((z - zs) i)
    have hsum := HasDerivAt.sum hi
    convert hsum using 1
    funext s'
    simp [g]
  have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv f =ᶠ[nhds t] g := by
    intro t ht
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs => (hfd s (Set.Ioo_subset_Icc_self hs)).deriv)
  have h0 : zs + (0 : ℝ) • (z - zs) = zs := by
    funext k
    simp
  have h1 : zs + (1 : ℝ) • (z - zs) = z := by
    funext k
    simp
  have hmain := Thomson.scalar_taylor_lower_bound f (2 * k * ∑ i : Fin N, ((z - zs) i) ^ 2)
    (fun t ht => (hfd t ht).differentiableAt)
    (fun t ht => ((hgd t (Set.Ioo_subset_Icc_self ht)).differentiableAt).congr_of_eventuallyEq
      (heq t ht))
    (by
      rw [(hfd 0 (Set.left_mem_Icc.mpr zero_le_one)).deriv]
      simp only [g, h0]
      exact Finset.sum_eq_zero (fun i _ => by rw [hcrit i, zero_mul]))
    (fun t ht => by
      rw [(heq t ht).deriv_eq, (hgd t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact hpos _ (hseg t (Set.Ioo_subset_Icc_self ht)) (z - zs))
  simp only [f, h0, h1] at hmain
  have e : ∑ i : Fin N, ((z - zs) i) ^ 2 = ∑ i : Fin N, (z i - zs i) ^ 2 := by
    exact Finset.sum_congr rfl (fun i _ => by simp)
  rw [e] at hmain
  linarith

end

end IJet

#print axioms IJet.gershgorin
#print axioms IJet.quad_change
#print axioms IJet.cong_variation
#print axioms IJet.growth_of_hessian_lower
