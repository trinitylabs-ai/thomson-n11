import Mathlib
import N11LocalBasin
import PairDotGeometry
import N11ShellChartData

/-!
# N=11 root shells: the rational chart, and the ball around the root in chart terms

The exact computations for the shells (`side_experiments/n11_claude_shell_exact_20261122/`) use a
product-geodesic chart with RATIONAL data: unit base points `P i`, orthogonal tangent vectors
`G1 i`, `G2 i = P i × G1 i` of equal length, and rational `2 × 19` matrices.  For a direction
`u : Fin 19 → ℝ` point `i` has the tangent vector `tang u i`, speed `al u i = |tang u i|`, and

  `shellChart r u i = cos (al u i * r) • P i + sin (al u i * r) • ehat u i`.

Contents.
1. The chart and its elementary properties (unit sphere, `shellChart r u i ⬝ P i = cos (al u i * r)`).
2. `ref_close`: after the exactly orthogonal rational map `alignB` and the relabelling
   `alignPerm`, the base points `P` are within `10⁻⁶` of the chart-centre configuration of
   `ThomsonN11ChartData` (the true offset is `1.3·10⁻⁷`).
3. `shell_ball`: by `n11_root_basin` (geodesic ball), every chart configuration whose
   geodesic radius `sqrt (Σ (al u i * r)²)` is at most `ρ` with `ρ + 10⁻⁶ ≤ 1/2000` has energy
   at least the root energy.

So the region `ρ ≤ 0.0004` of the shell chart is covered by the local theorem; the shells start
at chart radius `0.0001`.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace N11Shell
open Thomson

noncomputable section

/-! ### Tangent frame and chart -/

/-- First tangent vector at `P i`. -/
def G1 (i : Fin 11) : Fin 3 → ℝ := ![sc i * P i 1, -(sc i * P i 0), 0]

/-- Second tangent vector, `P i × G1 i`. -/
def G2 (i : Fin 11) : Fin 3 → ℝ :=
  ![sc i * P i 0 * P i 2, sc i * P i 1 * P i 2, -(sc i * ((P i 0) ^ 2 + (P i 1) ^ 2))]

theorem G1_0 (i : Fin 11) : G1 i 0 = sc i * P i 1 := rfl
theorem G1_1 (i : Fin 11) : G1 i 1 = -(sc i * P i 0) := rfl
theorem G1_2 (i : Fin 11) : G1 i 2 = 0 := rfl
theorem G2_0 (i : Fin 11) : G2 i 0 = sc i * P i 0 * P i 2 := rfl
theorem G2_1 (i : Fin 11) : G2 i 1 = sc i * P i 1 * P i 2 := rfl
theorem G2_2 (i : Fin 11) : G2 i 2 = -(sc i * ((P i 0) ^ 2 + (P i 1) ^ 2)) := rfl

/-- `γ_i = |G1 i|²`. -/
def gam (i : Fin 11) : ℝ := ∑ k : Fin 3, (G1 i k) ^ 2

/-- Chart matrix entry: point `i`, tangent direction `a`, chart coordinate `j`. -/
def Bq (i : Fin 11) (a : Fin 2) (j : Fin 19) : ℝ := Brow ⟨2 * i.val + a.val, by omega⟩ j

/-- Tangent vector of point `i` for the chart direction `u`. -/
def tang (u : Fin 19 → ℝ) (i : Fin 11) : Fin 3 → ℝ :=
  fun k => (∑ j : Fin 19, Bq i 0 j * u j) * G1 i k + (∑ j : Fin 19, Bq i 1 j * u j) * G2 i k

/-- Speed of point `i`. -/
noncomputable def al (u : Fin 19 → ℝ) (i : Fin 11) : ℝ :=
  Real.sqrt (∑ k : Fin 3, (tang u i k) ^ 2)

/-- Unit direction of motion of point `i` (a fixed unit tangent when the speed is zero). -/
noncomputable def ehat (u : Fin 19 → ℝ) (i : Fin 11) : Fin 3 → ℝ :=
  fun k => if al u i = 0 then G1 i k / Real.sqrt (gam i) else tang u i k / al u i

/-- The shell chart: every point moves on a great circle; `r` is the chart radius. -/
noncomputable def shellChart (r : ℝ) (u : Fin 19 → ℝ) : Thomson.Configuration 11 :=
  fun i => PairDot.rot (P i) (ehat u i) (al u i * r)

theorem P_unit (i : Fin 11) : (∑ k : Fin 3, (P i k) ^ 2) = 1 := by
  fin_cases i <;> norm_num [P, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem P_unit' (i : Fin 11) : (P i 0) ^ 2 + (P i 1) ^ 2 + (P i 2) ^ 2 = 1 := by
  have h := P_unit i
  rw [Fin.sum_univ_three] at h
  exact h

theorem gam_pos (i : Fin 11) : 0 < gam i := by
  unfold gam
  rw [Fin.sum_univ_three, G1_0, G1_1, G1_2]
  fin_cases i <;> norm_num [sc, P, Matrix.cons_val_two]

theorem G1_perp (i : Fin 11) : P i 0 * G1 i 0 + P i 1 * G1 i 1 + P i 2 * G1 i 2 = 0 := by
  rw [G1_0, G1_1, G1_2]
  ring

theorem G2_perp (i : Fin 11) : P i 0 * G2 i 0 + P i 1 * G2 i 1 + P i 2 * G2 i 2 = 0 := by
  rw [G2_0, G2_1, G2_2]
  ring

theorem tang_perp (u : Fin 19 → ℝ) (i : Fin 11) :
    P i 0 * tang u i 0 + P i 1 * tang u i 1 + P i 2 * tang u i 2 = 0 := by
  simp only [tang]
  linear_combination (∑ j : Fin 19, Bq i 0 j * u j) * G1_perp i
    + (∑ j : Fin 19, Bq i 1 j * u j) * G2_perp i

theorem al_nonneg (u : Fin 19 → ℝ) (i : Fin 11) : 0 ≤ al u i := Real.sqrt_nonneg _

theorem al_sq (u : Fin 19 → ℝ) (i : Fin 11) :
    (al u i) ^ 2 = (tang u i 0) ^ 2 + (tang u i 1) ^ 2 + (tang u i 2) ^ 2 := by
  unfold al
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _)), Fin.sum_univ_three]

theorem ehat_unit (u : Fin 19 → ℝ) (i : Fin 11) : (∑ k : Fin 3, (ehat u i k) ^ 2) = 1 := by
  rw [Fin.sum_univ_three]
  by_cases h : al u i = 0
  · simp only [ehat, if_pos h]
    have hg := gam_pos i
    have hs : Real.sqrt (gam i) ^ 2 = gam i := Real.sq_sqrt hg.le
    have hg3 : gam i = (G1 i 0) ^ 2 + (G1 i 1) ^ 2 + (G1 i 2) ^ 2 := by
      unfold gam
      rw [Fin.sum_univ_three]
    have hne : Real.sqrt (gam i) ^ 2 ≠ 0 := by
      rw [hs]
      exact hg.ne'
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hs, ← hg3]
    exact div_self hg.ne'
  · simp only [ehat, if_neg h]
    have ha := al_sq u i
    have hne : (al u i) ^ 2 ≠ 0 := pow_ne_zero 2 h
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← ha]
    exact div_self hne

theorem ehat_perp (u : Fin 19 → ℝ) (i : Fin 11) : Thomson.dot (P i) (ehat u i) = 0 := by
  unfold Thomson.dot
  rw [Fin.sum_univ_three]
  by_cases h : al u i = 0
  · simp only [ehat, if_pos h]
    have hp := G1_perp i
    have hrw : P i 0 * (G1 i 0 / Real.sqrt (gam i)) + P i 1 * (G1 i 1 / Real.sqrt (gam i))
        + P i 2 * (G1 i 2 / Real.sqrt (gam i))
        = (P i 0 * G1 i 0 + P i 1 * G1 i 1 + P i 2 * G1 i 2) / Real.sqrt (gam i) := by ring
    rw [hrw, hp, zero_div]
  · simp only [ehat, if_neg h]
    have hp := tang_perp u i
    have hrw : P i 0 * (tang u i 0 / al u i) + P i 1 * (tang u i 1 / al u i)
        + P i 2 * (tang u i 2 / al u i)
        = (P i 0 * tang u i 0 + P i 1 * tang u i 1 + P i 2 * tang u i 2) / al u i := by ring
    rw [hrw, hp, zero_div]

theorem shellChart_unit (r : ℝ) (u : Fin 19 → ℝ) : Thomson.OnUnitSphere (shellChart r u) :=
  fun i => PairDot.rot_unit (P_unit i) (ehat_unit u i) (ehat_perp u i) (al u i * r)

/-- Each chart point makes the angle `al u i * r` with its base point. -/
theorem shellChart_dot (r : ℝ) (u : Fin 19 → ℝ) (i : Fin 11) :
    (∑ k : Fin 3, shellChart r u i k * P i k) = Real.cos (al u i * r) := by
  have hP := P_unit' i
  have he := ehat_perp u i
  unfold Thomson.dot at he
  rw [Fin.sum_univ_three] at he
  simp only [shellChart, PairDot.rot, Fin.sum_univ_three]
  linear_combination (Real.cos (al u i * r)) * hP + (Real.sin (al u i * r)) * he

/-! ### Alignment with the chart centre of `ThomsonN11ChartData` -/

theorem alignB_orth : Thomson.ColumnsOrthonormal alignB := by
  intro l m
  fin_cases l <;> fin_cases m <;> norm_num [alignB, Fin.sum_univ_succ]

/-- The relabelling: Lean index `i` corresponds to MAIN's index `alignFun i`. -/
def alignPerm : Equiv.Perm (Fin 11) where
  toFun := alignFun
  invFun := alignInv
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

theorem dot_lin (B : Fin 3 → Fin 3 → ℝ) (hB : Thomson.ColumnsOrthonormal B) (a b : Fin 3 → ℝ) :
    (∑ k : Fin 3, Thomson.lin B a k * Thomson.lin B b k) = ∑ k : Fin 3, a k * b k := by
  have h00 : B 0 0 * B 0 0 + B 1 0 * B 1 0 + B 2 0 * B 2 0 = 1 := by
    have h := hB 0 0
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h11 : B 0 1 * B 0 1 + B 1 1 * B 1 1 + B 2 1 * B 2 1 = 1 := by
    have h := hB 1 1
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h22 : B 0 2 * B 0 2 + B 1 2 * B 1 2 + B 2 2 * B 2 2 = 1 := by
    have h := hB 2 2
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h01 : B 0 0 * B 0 1 + B 1 0 * B 1 1 + B 2 0 * B 2 1 = 0 := by
    have h := hB 0 1
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  have h02 : B 0 0 * B 0 2 + B 1 0 * B 1 2 + B 2 0 * B 2 2 = 0 := by
    have h := hB 0 2
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  have h12 : B 0 1 * B 0 2 + B 1 1 * B 1 2 + B 2 1 * B 2 2 = 0 := by
    have h := hB 1 2
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  simp only [Thomson.lin, Fin.sum_univ_three]
  linear_combination (a 0 * b 0) * h00 + (a 1 * b 1) * h11 + (a 2 * b 2) * h22
    + (a 0 * b 1 + a 1 * b 0) * h01 + (a 0 * b 2 + a 2 * b 0) * h02
    + (a 1 * b 2 + a 2 * b 1) * h12

/-- The base points in the frame and labelling of `ThomsonN11ChartData`. -/
def refCfg : Thomson.Configuration 11 := fun i => Thomson.lin alignB (P (alignPerm i))

theorem refCfg_unit : Thomson.OnUnitSphere refCfg := fun i =>
  (Thomson.sqNorm_lin alignB alignB_orth (P (alignPerm i))).trans (P_unit (alignPerm i))

theorem sq_sub_le_two (r b c : ℝ) : (r - c) ^ 2 ≤ 2 * (r - b) ^ 2 + 2 * (b - c) ^ 2 := by
  have e : 2 * (r - b) ^ 2 + 2 * (b - c) ^ 2 - (r - c) ^ 2 = (r - 2 * b + c) ^ 2 := by ring
  linarith [sq_nonneg (r - 2 * b + c), e]

theorem sqrt_ge_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ Real.sqrt x ∧ Real.sqrt x ≤ 1 := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hs1 : Real.sqrt x ≤ 1 := by
    by_contra hcon
    have hlt : 1 < Real.sqrt x := not_le.mp hcon
    have h2 : (1 : ℝ) * 1 < Real.sqrt x * Real.sqrt x :=
      mul_lt_mul'' hlt hlt (by norm_num) (by norm_num)
    linarith
  have h3 : Real.sqrt x * Real.sqrt x ≤ Real.sqrt x * 1 := mul_le_mul_of_nonneg_left hs1 hs0
  exact ⟨by linarith, hs1⟩

set_option maxHeartbeats 1000000 in
/-- Core estimate: `r` close to `b = h / |h|` and `b ⬝ c = sqrt x` with `x` close to 1 give
`r` close to `c`.  Everything on the right-hand side is rational when `r`, `h`, `x` are. -/
theorem close_core (r b c h : Fin 3 → ℝ) (x n : ℝ)
    (hr : (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 = 1) (hc : (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 = 1)
    (hn : 0 < n) (hnn : n ^ 2 = h 0 * h 0 + h 1 * h 1 + h 2 * h 2)
    (hb0 : b 0 = n⁻¹ * h 0) (hb1 : b 1 = n⁻¹ * h 1) (hb2 : b 2 = n⁻¹ * h 2)
    (hbc : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = Real.sqrt x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hrh : 0 ≤ r 0 * h 0 + r 1 * h 1 + r 2 * h 2) :
    ((r 0 - c 0) ^ 2 + (r 1 - c 1) ^ 2 + (r 2 - c 2) ^ 2)
        * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))
      ≤ (8 - 4 * x) * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))
          - 8 * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2) := by
  have hni : n⁻¹ * n = 1 := by
    have hne : n ≠ 0 := ne_of_gt hn
    first
      | exact inv_mul_cancel₀ hne
      | field_simp
  have hnip : 0 < n⁻¹ := inv_pos.mpr hn
  have hbu : (b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2 = 1 := by
    rw [hb0, hb1, hb2]
    linear_combination (-(n⁻¹) ^ 2) * hnn + (n⁻¹ * n + 1) * hni
  have hrb : r 0 * b 0 + r 1 * b 1 + r 2 * b 2 = n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2) := by
    rw [hb0, hb1, hb2]
    ring
  have hA : (r 0 - b 0) ^ 2 + (r 1 - b 1) ^ 2 + (r 2 - b 2) ^ 2
      = 2 - 2 * (n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)) := by
    linear_combination hr + hbu - 2 * hrb
  have hB : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 + (b 2 - c 2) ^ 2 = 2 - 2 * Real.sqrt x := by
    linear_combination hbu + hc - 2 * hbc
  have htri : (r 0 - c 0) ^ 2 + (r 1 - c 1) ^ 2 + (r 2 - c 2) ^ 2
      ≤ 2 * ((r 0 - b 0) ^ 2 + (r 1 - b 1) ^ 2 + (r 2 - b 2) ^ 2)
        + 2 * ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 + (b 2 - c 2) ^ 2) := by
    have t0 := sq_sub_le_two (r 0) (b 0) (c 0)
    have t1 := sq_sub_le_two (r 1) (b 1) (c 1)
    have t2 := sq_sub_le_two (r 2) (b 2) (c 2)
    linarith
  have hsq := sqrt_ge_self hx0 hx1
  have hsx : x ≤ Real.sqrt x := hsq.1
  have hbound : (r 0 - c 0) ^ 2 + (r 1 - c 1) ^ 2 + (r 2 - c 2) ^ 2
      ≤ 8 - 4 * x - 4 * (n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)) := by
    linarith [htri, hA, hB, hsx]
  have h2n : 0 ≤ 1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) - 2 * n := by
    have e : (n - 1) ^ 2 = n ^ 2 - 2 * n + 1 := by ring
    linarith [sq_nonneg (n - 1), e, hnn]
  have h3 : 2 ≤ n⁻¹ * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2)) := by
    have hm := mul_le_mul_of_nonneg_left
      (show 2 * n ≤ 1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) by linarith) hnip.le
    have e : n⁻¹ * (2 * n) = 2 * (n⁻¹ * n) := by ring
    linarith [hm, e, hni]
  have hQ1 : 0 < 1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) := by
    linarith [sq_nonneg n, hnn]
  have h4 : 2 * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)
      ≤ n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)
          * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2)) := by
    have hm := mul_nonneg hrh (sub_nonneg.mpr h3)
    have e : (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)
          * (n⁻¹ * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2)) - 2)
        = n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2) * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))
          - 2 * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2) := by ring
    linarith [hm, e]
  have h5 := mul_le_mul_of_nonneg_right hbound hQ1.le
  have e5 : (8 - 4 * x - 4 * (n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)))
        * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))
      = (8 - 4 * x) * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))
        - 4 * (n⁻¹ * (r 0 * h 0 + r 1 * h 1 + r 2 * h 2)
            * (1 + (h 0 * h 0 + h 1 * h 1 + h 2 * h 2))) := by ring
  linarith [h5, e5, h4]

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
/-- `base ⬝ chart = sqrt radicand` in an orthonormal frame. -/
theorem base_dot_chart (b t s : Point) (hf : OrthonormalFrame b t s) (z : Params) :
    b 0 * chart b t s z 0 + b 1 * chart b t s z 1 + b 2 * chart b t s z 2
      = Real.sqrt (radicand z) := by
  have hbb := hf.base_unit
  have hbt := hf.base_tangent
  have hbs := hf.base_second
  simp only [ThomsonNormalizedSphereChart.dot, Fin.sum_univ_three] at hbb hbt hbs
  simp only [chart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (Real.sqrt (radicand z)) * hbb + (z 0) * hbt + (z 1) * hbs

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
theorem cfg_site (j : Fin 9) :
    configuration center (siteIndex j)
      = chart (base j) (tangent j) (second j) (siteParams center j) := by
  fin_cases j <;> rfl

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
/-- The nine chart sites. -/
theorem site_close (j : Fin 9) :
    Thomson.sqDistance (refCfg (siteIndex j)) (configuration center (siteIndex j))
      ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
  have hpos := hint_norm_positive (siteIndex j)
  simp only [ThomsonNormalizedSphereChart.dot, Fin.sum_univ_three] at hpos
  have hn : 0 < Real.sqrt (hint (siteIndex j) 0 * hint (siteIndex j) 0
      + hint (siteIndex j) 1 * hint (siteIndex j) 1
      + hint (siteIndex j) 2 * hint (siteIndex j) 2) := Real.sqrt_pos.mpr hpos
  have hnn := Real.sq_sqrt hpos.le
  have hcu := configuration_onUnitSphere center center_mem_cube (siteIndex j)
  rw [Fin.sum_univ_three, cfg_site j] at hcu
  have hru := refCfg_unit (siteIndex j)
  rw [Fin.sum_univ_three] at hru
  have hbc := base_dot_chart (base j) (tangent j) (second j) (actual_frames j)
    (siteParams center j)
  have hx0 : 0 ≤ radicand (siteParams center j) :=
    le_trans (by norm_num) (pair_radicand_lower center center_mem_cube j).le
  have hx1 : radicand (siteParams center j) ≤ 1 := by
    unfold radicand
    nlinarith [sq_nonneg (siteParams center j 0), sq_nonneg (siteParams center j 1)]
  have hbk : ∀ k : Fin 3, base j k
      = (Real.sqrt (hint (siteIndex j) 0 * hint (siteIndex j) 0
          + hint (siteIndex j) 1 * hint (siteIndex j) 1
          + hint (siteIndex j) 2 * hint (siteIndex j) 2))⁻¹ * hint (siteIndex j) k := by
    intro k
    simp [base, ThomsonNormalizedSphereChart.normalize, ThomsonNormalizedSphereChart.dot,
      Fin.sum_univ_three]
  have hrh : 0 ≤ refCfg (siteIndex j) 0 * hint (siteIndex j) 0
      + refCfg (siteIndex j) 1 * hint (siteIndex j) 1
      + refCfg (siteIndex j) 2 * hint (siteIndex j) 2 := by
    fin_cases j <;>
      norm_num [refCfg, Thomson.lin, alignB, alignPerm, alignFun, P, hint, siteIndex,
        Fin.sum_univ_succ, Matrix.cons_val_two]
  have hcore := close_core (refCfg (siteIndex j))
    (base j) (chart (base j) (tangent j) (second j) (siteParams center j))
    (hint (siteIndex j)) (radicand (siteParams center j)) _ hru hcu hn hnn
    (hbk 0) (hbk 1) (hbk 2) hbc hx0 hx1 hrh
  have hQ1 : 0 < 1 + (hint (siteIndex j) 0 * hint (siteIndex j) 0
      + hint (siteIndex j) 1 * hint (siteIndex j) 1
      + hint (siteIndex j) 2 * hint (siteIndex j) 2) := by linarith
  have hnum : (8 - 4 * radicand (siteParams center j))
        * (1 + (hint (siteIndex j) 0 * hint (siteIndex j) 0
          + hint (siteIndex j) 1 * hint (siteIndex j) 1
          + hint (siteIndex j) 2 * hint (siteIndex j) 2))
      - 8 * (refCfg (siteIndex j) 0 * hint (siteIndex j) 0
          + refCfg (siteIndex j) 1 * hint (siteIndex j) 1
          + refCfg (siteIndex j) 2 * hint (siteIndex j) 2)
      ≤ (1 / 10 ^ 6 : ℝ) ^ 2
        * (1 + (hint (siteIndex j) 0 * hint (siteIndex j) 0
          + hint (siteIndex j) 1 * hint (siteIndex j) 1
          + hint (siteIndex j) 2 * hint (siteIndex j) 2)) := by
    fin_cases j <;>
      norm_num [radicand, siteParams, center, refCfg, Thomson.lin, alignB, alignPerm, alignFun,
        P, hint, siteIndex, Fin.sum_univ_succ, Matrix.cons_val_two]
  rw [cfg_site j]
  unfold Thomson.sqDistance
  rw [Fin.sum_univ_three]
  exact le_of_mul_le_mul_right (le_trans hcore hnum) hQ1

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
/-- Point 0 (the north pole of the Lean chart). -/
theorem north_close :
    Thomson.sqDistance (refCfg 0) (configuration center 0) ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
  have h : configuration center 0 = north := rfl
  rw [h]
  norm_num [Thomson.sqDistance, refCfg, Thomson.lin, alignB, alignPerm, alignFun, P, north,
    Fin.sum_univ_succ, Matrix.cons_val_two]

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
/-- Point 1 (the meridian point of the Lean chart). -/
theorem meridian_close :
    Thomson.sqDistance (refCfg 1) (configuration center 1) ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
  have hcfg : configuration center 1 = meridianChart meridianBase (center 0) := rfl
  have hpos := hint_norm_positive 1
  simp only [ThomsonNormalizedSphereChart.dot, Fin.sum_univ_three] at hpos
  have hn : 0 < Real.sqrt (hint 1 0 * hint 1 0 + hint 1 1 * hint 1 1 + hint 1 2 * hint 1 2) :=
    Real.sqrt_pos.mpr hpos
  have hnn := Real.sq_sqrt hpos.le
  have hcu := configuration_onUnitSphere center center_mem_cube 1
  rw [Fin.sum_univ_three, hcfg] at hcu
  have hru := refCfg_unit 1
  rw [Fin.sum_univ_three] at hru
  have hbb := meridian_base_unit
  have hbt := meridian_tangent_orthogonal meridianBase
  simp only [ThomsonNormalizedSphereChart.dot, Fin.sum_univ_three] at hbb hbt
  have hbc : meridianBase 0 * meridianChart meridianBase (center 0) 0
      + meridianBase 1 * meridianChart meridianBase (center 0) 1
      + meridianBase 2 * meridianChart meridianBase (center 0) 2
      = Real.sqrt (1 - (center 0) ^ 2) := by
    simp only [meridianChart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (Real.sqrt (1 - (center 0) ^ 2)) * hbb + (center 0) * hbt
  have hx0 : 0 ≤ 1 - (center 0) ^ 2 :=
    le_trans (by norm_num) (meridian_radicand_lower center center_mem_cube).le
  have hx1 : 1 - (center 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (center 0)]
  have hbk : ∀ k : Fin 3, meridianBase k
      = (Real.sqrt (hint 1 0 * hint 1 0 + hint 1 1 * hint 1 1 + hint 1 2 * hint 1 2))⁻¹ * hint 1 k := by
    intro k
    simp [meridianBase, ThomsonNormalizedSphereChart.normalize, ThomsonNormalizedSphereChart.dot,
      Fin.sum_univ_three]
  have hrh : 0 ≤ refCfg 1 0 * hint 1 0 + refCfg 1 1 * hint 1 1 + refCfg 1 2 * hint 1 2 := by
    norm_num [refCfg, Thomson.lin, alignB, alignPerm, alignFun, P, hint, Fin.sum_univ_succ,
      Matrix.cons_val_two]
  have hcore := close_core (refCfg 1) meridianBase (meridianChart meridianBase (center 0))
    (hint 1) (1 - (center 0) ^ 2) _ hru hcu hn hnn (hbk 0) (hbk 1) (hbk 2) hbc hx0 hx1 hrh
  have hQ1 : 0 < 1 + (hint 1 0 * hint 1 0 + hint 1 1 * hint 1 1 + hint 1 2 * hint 1 2) := by linarith
  have hnum : (8 - 4 * (1 - (center 0) ^ 2)) * (1 + (hint 1 0 * hint 1 0 + hint 1 1 * hint 1 1 + hint 1 2 * hint 1 2))
      - 8 * (refCfg 1 0 * hint 1 0 + refCfg 1 1 * hint 1 1 + refCfg 1 2 * hint 1 2)
      ≤ (1 / 10 ^ 6 : ℝ) ^ 2 * (1 + (hint 1 0 * hint 1 0 + hint 1 1 * hint 1 1 + hint 1 2 * hint 1 2)) := by
    norm_num [center, refCfg, Thomson.lin, alignB, alignPerm, alignFun, P, hint,
      Fin.sum_univ_succ, Matrix.cons_val_two]
  rw [hcfg]
  unfold Thomson.sqDistance
  rw [Fin.sum_univ_three]
  exact le_of_mul_le_mul_right (le_trans hcore hnum) hQ1

open ThomsonNormalizedSphereChart ThomsonN11ChartData in
/-- **Offset between the two charts.**  After `alignB` and `alignPerm`, the rational base points
of the shell chart are within `10⁻⁶` of the chart-centre configuration (true value `1.3·10⁻⁷`). -/
theorem ref_close (i : Fin 11) :
    Thomson.sqDistance (refCfg i) (configuration center i) ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
  fin_cases i
  · exact north_close
  · exact meridian_close
  · exact site_close 0
  · exact site_close 1
  · exact site_close 2
  · exact site_close 3
  · exact site_close 4
  · exact site_close 5
  · exact site_close 6
  · exact site_close 7
  · exact site_close 8

open ThomsonN11ChartData ThomsonN11Stationarity in
/-- **The ball around the root, in the shell chart.**  For the root `zstar` of `n11_root_basin`:
every configuration of the shell chart whose geodesic radius `sqrt (Σ (al u i * r)²)` is at most
`ρ`, with `ρ + 10⁻⁶ ≤ 1/2000`, has energy at least the root energy. -/
theorem shell_ball :
    ∃ zstar : Parameters,
      Thomson.Stationary (configuration zstar)
      ∧ (40596450508190605 : ℝ) / 10 ^ 15 ≤ Thomson.energy (configuration zstar)
      ∧ Thomson.energy (configuration zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15
      ∧ ∀ (u : Fin 19 → ℝ) (r ρ : ℝ), 0 ≤ ρ → ρ + 1 / 10 ^ 6 ≤ 1 / 2000 →
          ∑ i : Fin 11, (al u i * r) ^ 2 ≤ ρ ^ 2 →
          Thomson.energy (configuration zstar) ≤ Thomson.energy (shellChart r u) := by
  obtain ⟨zstar, _, _, hst, hlo, hhi, _, _, _, _, hgeo⟩ := n11_root_basin
  refine ⟨zstar, hst, hlo, hhi, ?_⟩
  intro u r ρ hρ hsum hβ
  refine hgeo refCfg (shellChart r u) (1 / 10 ^ 6) ρ (fun i => al u (alignPerm i) * r)
    alignPerm alignB refCfg_unit (shellChart_unit r u) alignB_orth (by norm_num) hρ hsum
    ?_ ?_ ?_
  · intro i
    exact ref_close i
  · intro i
    show (∑ k : Fin 3, Thomson.lin alignB (shellChart r u (alignPerm i)) k
        * Thomson.lin alignB (P (alignPerm i)) k) = Real.cos (al u (alignPerm i) * r)
    rw [dot_lin alignB alignB_orth]
    exact shellChart_dot r u (alignPerm i)
  · have h := Equiv.sum_comp alignPerm (fun j => (al u j * r) ^ 2)
    calc ∑ i : Fin 11, (al u (alignPerm i) * r) ^ 2 = ∑ i : Fin 11, (al u i * r) ^ 2 := h
      _ ≤ ρ ^ 2 := hβ

end

end N11Shell

#print axioms N11Shell.shellChart_unit
#print axioms N11Shell.shellChart_dot
#print axioms N11Shell.close_core
#print axioms N11Shell.site_close
#print axioms N11Shell.ref_close
#print axioms N11Shell.shell_ball
