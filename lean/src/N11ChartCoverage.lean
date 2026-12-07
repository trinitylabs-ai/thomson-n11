import Mathlib
import N11GaugeCompleteness
import GaugeFrameEstimate

/-!
# Chart coverage near the N=11 chart center

`chart_coverage`: an eleven-point configuration on the unit sphere that is
within `1/10000` (Euclidean distance, point by point) of the chart-center
configuration `configuration center` is, after an orthogonal map, of the form
`configuration z` with `z` within `19/20000` of the chart center in every
coordinate.

The orthogonal map is the gauge matrix of points 0 and 1 (it sends point 0 to
the north pole and point 1 to the meridian half-plane); the parameters are read
off with the exact inverse of the chart.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart
open scoped Matrix

noncomputable section

/-! ### Small generic lemmas -/

theorem abs_le_of_sq {x ρ : ℝ} (h : x ^ 2 ≤ ρ ^ 2) (hρ : 0 ≤ ρ) : |x| ≤ ρ := by
  rw [abs_le]
  constructor <;> nlinarith

theorem dot_self_eq (p : Point) : dot p p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  simp only [dot, Fin.sum_univ_three]
  ring

theorem dot_expand (p w : Point) : dot p w = p 0 * w 0 + p 1 * w 1 + p 2 * w 2 := by
  simp only [dot, Fin.sum_univ_three]

theorem sqrt_half_lower {r : ℝ} (h : (1 / 2 : ℝ) < r) : (7 / 10 : ℝ) < Real.sqrt r := by
  have hr : 0 ≤ r := by linarith
  have hs := Real.sq_sqrt hr
  have h0 := Real.sqrt_nonneg r
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc') (add_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) h0)]

/-- Dot products with a unit vector move by at most the distance. -/
theorem dot_close (q p w : Point) (hw : dot w w = 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : Thomson.sqDistance q p ≤ ρ ^ 2) : |dot q w - dot p w| ≤ ρ := by
  rw [dot_self_eq] at hw
  simp only [Thomson.sqDistance, Fin.sum_univ_three] at h
  have hcs := Thomson.cs3 (q 0 - p 0) (q 1 - p 1) (q 2 - p 2) (w 0) (w 1) (w 2)
  rw [hw, mul_one] at hcs
  have e : dot q w - dot p w
      = (q 0 - p 0) * w 0 + (q 1 - p 1) * w 1 + (q 2 - p 2) * w 2 := by
    rw [dot_expand, dot_expand]
    ring
  rw [e]
  exact abs_le_of_sq (le_trans hcs h) hρ

/-! ### Coordinates of the meridian chart -/

theorem meridianChart_apply (b : Point) (a : ℝ) (k : Fin 3) :
    meridianChart b a k = Real.sqrt (1 - a ^ 2) * b k + a * meridianTangent b k := rfl

theorem meridianTangent_zero (b : Point) : meridianTangent b 0 = -b 2 := rfl
theorem meridianTangent_one (b : Point) : meridianTangent b 1 = 0 := rfl
theorem meridianTangent_two (b : Point) : meridianTangent b 2 = b 0 := rfl

/-! ### Exact inverse of the charts -/

theorem chart_inverse (b t s q : Point) (hf : OrthonormalFrame b t s) (hq : dot q q = 1)
    (hb : 0 < dot q b) : chart b t s ![dot q t, dot q s] = q := by
  have hexp := frame_expansion b t s q hf
  have hpar : dot q q = dot q b * dot q b + dot q t * dot q t + dot q s * dot q s := by
    have h := congrArg (dot q) hexp
    simp only [dot_add_right, dot_smul_right] at h
    exact h
  have hrad : radicand ![dot q t, dot q s] = (dot q b) ^ 2 := by
    have e : radicand ![dot q t, dot q s] = 1 - (dot q t) ^ 2 - (dot q s) ^ 2 := rfl
    rw [e]
    nlinarith [hpar, hq]
  have e0 : (![dot q t, dot q s] : Params) 0 = dot q t := rfl
  have e1 : (![dot q t, dot q s] : Params) 1 = dot q s := rfl
  unfold chart
  rw [hrad, Real.sqrt_sq hb.le, e0, e1]
  exact hexp.symm

theorem meridian_inverse (b q : Point) (hbu : dot b b = 1) (hby : b 1 = 0) (hq : dot q q = 1)
    (hqy : q 1 = 0) (hpos : 0 < dot q b) :
    meridianChart b (dot q (meridianTangent b)) = q := by
  have hb0 := hbu
  rw [dot_self_eq] at hb0
  have hq0 := hq
  rw [dot_self_eq] at hq0
  have eb : (b 1) ^ 2 = 0 := by rw [hby]; norm_num
  have eq : (q 1) ^ 2 = 0 := by rw [hqy]; norm_num
  have hb' : (b 0) ^ 2 + (b 2) ^ 2 = 1 := by linarith
  have hq' : (q 0) ^ 2 + (q 2) ^ 2 = 1 := by linarith
  have hd : dot q b = q 0 * b 0 + q 2 * b 2 := by
    rw [dot_expand, hqy, hby]
    ring
  have ha : dot q (meridianTangent b) = -(q 0 * b 2) + q 2 * b 0 := by
    rw [dot_expand, meridianTangent_zero, meridianTangent_one, meridianTangent_two]
    ring
  have hrad : 1 - (dot q (meridianTangent b)) ^ 2 = (dot q b) ^ 2 := by
    rw [ha, hd]
    linear_combination (-1 : ℝ) * hq' - ((q 0) ^ 2 + (q 2) ^ 2) * hb'
  have hsqrt : Real.sqrt (1 - (dot q (meridianTangent b)) ^ 2) = dot q b := by
    rw [hrad, Real.sqrt_sq hpos.le]
  funext k
  fin_cases k
  · show meridianChart b (dot q (meridianTangent b)) 0 = q 0
    rw [meridianChart_apply, meridianTangent_zero, hsqrt, ha, hd]
    linear_combination (q 0) * hb'
  · show meridianChart b (dot q (meridianTangent b)) 1 = q 1
    rw [meridianChart_apply, meridianTangent_one, hby, hqy]
    ring
  · show meridianChart b (dot q (meridianTangent b)) 2 = q 2
    rw [meridianChart_apply, meridianTangent_two, hsqrt, ha, hd]
    linear_combination (q 2) * hb'

/-! ### Dot products of chart points with their frames -/

theorem chart_dot_t (b t s : Point) (hf : OrthonormalFrame b t s) (z : Params) :
    dot (chart b t s z) t = z 0 := by
  have hst : dot s t = 0 := by rw [dot_comm]; exact hf.tangent_second
  unfold chart
  rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
    hf.base_tangent, hf.tangent_unit, hst]
  ring

theorem chart_dot_s (b t s : Point) (hf : OrthonormalFrame b t s) (z : Params) :
    dot (chart b t s z) s = z 1 := by
  unfold chart
  rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
    hf.base_second, hf.tangent_second, hf.second_unit]
  ring

theorem chart_dot_b (b t s : Point) (hf : OrthonormalFrame b t s) (z : Params) :
    dot (chart b t s z) b = Real.sqrt (radicand z) := by
  have htb : dot t b = 0 := by rw [dot_comm]; exact hf.base_tangent
  have hsb : dot s b = 0 := by rw [dot_comm]; exact hf.base_second
  unfold chart
  rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
    hf.base_unit, htb, hsb]
  ring

theorem meridian_dot_t (b : Point) (hb : dot b b = 1) (hy : b 1 = 0) (a : ℝ) :
    dot (meridianChart b a) (meridianTangent b) = a := by
  unfold meridianChart
  rw [dot_add_left, dot_smul_left, dot_smul_left, meridian_tangent_orthogonal,
    meridian_tangent_unit b hb hy]
  ring

theorem meridian_dot_b (b : Point) (hb : dot b b = 1) (a : ℝ) :
    dot (meridianChart b a) b = Real.sqrt (1 - a ^ 2) := by
  have h : dot (meridianTangent b) b = 0 := by
    rw [dot_comm]
    exact meridian_tangent_orthogonal b
  unfold meridianChart
  rw [dot_add_left, dot_smul_left, dot_smul_left, hb, h]
  ring

/-! ### The center configuration -/

theorem center_unit (i : Fin 11) :
    (configuration center i 0) ^ 2 + (configuration center i 1) ^ 2
      + (configuration center i 2) ^ 2 = 1 := by
  have h : (∑ k : Fin 3, (configuration center i k) ^ 2) = 1 :=
    configuration_onUnitSphere center center_mem_cube i
  rw [Fin.sum_univ_three] at h
  exact h

theorem center_meridian_y : configuration center 1 1 = 0 := by
  rw [configuration_one, meridianChart_apply, meridianTangent_one, meridian_base_y]
  ring

theorem center_meridian_z : |configuration center 1 2| ≤ 1 / 5 := by
  have hd := abs_lt.mp (configuration_displacement center center_mem_cube 1 2)
  have hpos : 0 < dot (hint 1) (hint 1) := hint_norm_positive 1
  have hs : 0 < Real.sqrt (dot (hint 1) (hint 1)) := Real.sqrt_pos.mpr hpos
  have hsl : (999 / 1000 : ℝ) ≤ Real.sqrt (dot (hint 1) (hint 1)) :=
    sqrt_lower_of_squared_norm (hint 1) (hint_squared_norm_lower 1)
  have hz1 : (0 : ℝ) ≤ hint 1 2 := by
    show (0 : ℝ) ≤ (6065794181033067 / 36028797018963968 : ℝ)
    norm_num
  have hz2 : hint 1 2 ≤ (17 / 100 : ℝ) := by
    show (6065794181033067 / 36028797018963968 : ℝ) ≤ 17 / 100
    norm_num
  have heq : reference 1 2 = (Real.sqrt (dot (hint 1) (hint 1)))⁻¹ * hint 1 2 := rfl
  have hr1 : 0 ≤ reference 1 2 := by
    rw [heq]
    exact mul_nonneg (inv_nonneg.mpr hs.le) hz1
  have hr2 : reference 1 2 ≤ 171 / 1000 := by
    rw [heq, inv_mul_eq_div, div_le_iff₀ hs]
    linarith
  rw [abs_le]
  constructor <;> linarith [hd.1, hd.2]

theorem center_meridian_x : (9 / 10 : ℝ) ≤ configuration center 1 0 := by
  have hu := center_unit 1
  have hy0 : (configuration center 1 1) ^ 2 = 0 := by
    rw [center_meridian_y]
    norm_num
  have h2 : (configuration center 1 2) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    Thomson.sq_le_of_abs center_meridian_z
  have hpos := meridian_x_positive center center_mem_cube
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith [mul_pos (sub_pos.mpr hc') (add_pos (by norm_num : (0 : ℝ) < 9 / 10) hpos)]

/-! ### Bounds needed by the gauge estimate -/

theorem north_bounds (n : Point) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (h : Thomson.sqDistance n (configuration center 0) ≤ (1 / 10000 : ℝ) ^ 2) :
    |n 0| ≤ 1 / 10000 ∧ |n 1| ≤ 1 / 10000 ∧ 2 - 2 * n 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
  have h' : (n 0 - 0) ^ 2 + (n 1 - 0) ^ 2 + (n 2 - 1) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
    simp only [Thomson.sqDistance, Fin.sum_univ_three] at h
    exact h
  refine ⟨abs_le_of_sq (by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2 - 1)]) (by norm_num),
    abs_le_of_sq (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2 - 1)]) (by norm_num), ?_⟩
  nlinarith

theorem meridian_bounds (v : Point)
    (h : Thomson.sqDistance v (configuration center 1) ≤ (1 / 10000 : ℝ) ^ 2) :
    |v 1| ≤ 1 / 10000 ∧ 9 / 10 - 1 / 10000 ≤ v 0 ∧ |v 2| ≤ 1 / 5 + 1 / 10000 := by
  simp only [Thomson.sqDistance, Fin.sum_univ_three] at h
  rw [center_meridian_y] at h
  have hx := center_meridian_x
  have hz := abs_le.mp center_meridian_z
  have s0 := sq_nonneg (v 0 - configuration center 1 0)
  have s1 := sq_nonneg (v 1 - 0)
  have s2 := sq_nonneg (v 2 - configuration center 1 2)
  have b0 : |v 0 - configuration center 1 0| ≤ 1 / 10000 :=
    abs_le_of_sq (by linarith) (by norm_num)
  have b1 : |v 1 - 0| ≤ 1 / 10000 :=
    abs_le_of_sq (by linarith) (by norm_num)
  have b2 : |v 2 - configuration center 1 2| ≤ 1 / 10000 :=
    abs_le_of_sq (by linarith) (by norm_num)
  rw [sub_zero] at b1
  have c0 := abs_le.mp b0
  have c2 := abs_le.mp b2
  refine ⟨b1, by linarith [c0.1], ?_⟩
  rw [abs_le]
  constructor <;> linarith [c2.1, c2.2, hz.1, hz.2]

/-- Componentwise bounds on all 19 parameters from the meridian and site bounds. -/
theorem params_bound (z z' : Parameters) (R : ℝ) (h0 : |z 0 - z' 0| ≤ R)
    (hs0 : ∀ i : Fin 9, |siteParams z i 0 - siteParams z' i 0| ≤ R)
    (hs1 : ∀ i : Fin 9, |siteParams z i 1 - siteParams z' i 1| ≤ R) :
    ∀ j, |z j - z' j| ≤ R := by
  intro j
  fin_cases j
  · exact h0
  · exact hs0 0
  · exact hs1 0
  · exact hs0 1
  · exact hs1 1
  · exact hs0 2
  · exact hs1 2
  · exact hs0 3
  · exact hs1 3
  · exact hs0 4
  · exact hs1 4
  · exact hs0 5
  · exact hs1 5
  · exact hs0 6
  · exact hs1 6
  · exact hs0 7
  · exact hs1 7
  · exact hs0 8
  · exact hs1 8

/-! ### Assembly -/

/-- If an orthogonal matrix with diagonal close to one sends point 0 of a nearby
configuration to the north pole and point 1 into the plane `y = 0`, the image is a
chart configuration with parameters close to the chart center. -/
theorem coverage_of_gauge (A : Fin 3 → Fin 3 → ℝ) (hcols : Thomson.ColumnsOrthonormal A)
    (hrow : ∀ k : Fin 3, (A k 0) ^ 2 + (A k 1) ^ 2 + (A k 2) ^ 2 = 1)
    (hdef : (2 - 2 * A 0 0) + (2 - 2 * A 1 1) + (2 - 2 * A 2 2) ≤ (7 / 20000 : ℝ) ^ 2)
    (y : Thomson.Configuration 11) (hy : Thomson.OnUnitSphere y)
    (hclose : ∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ (1 / 10000 : ℝ) ^ 2)
    (hN : Thomson.lin A (y 0) = north) (hM : Thomson.lin A (y 1) 1 = 0) :
    ∃ z : Parameters, (∀ j, |z j - center j| ≤ 19 / 20000)
      ∧ Thomson.rotate A y = configuration z := by
  have hq : ∀ i, Thomson.sqDistance (Thomson.lin A (y i)) (configuration center i)
      ≤ (9 / 20000 : ℝ) ^ 2 := by
    intro i
    have h := Thomson.near_identity A hcols hrow (configuration center i) (y i) (center_unit i)
      (1 / 10000) (7 / 20000) (by norm_num) (by norm_num) (hclose i) hdef
    have e : (1 / 10000 + 7 / 20000 : ℝ) = 9 / 20000 := by norm_num
    rw [e] at h
    exact h
  have hqu : ∀ i, dot (Thomson.lin A (y i)) (Thomson.lin A (y i)) = 1 := by
    intro i
    have h := Thomson.sqNorm_lin A hcols (y i)
    have h1 : (∑ k : Fin 3, (y i k) ^ 2) = 1 := hy i
    rw [h1, Fin.sum_univ_three] at h
    rw [dot_self_eq]
    exact h
  have hpos1 : 0 < dot (Thomson.lin A (y 1)) meridianBase := by
    have h := dot_close (Thomson.lin A (y 1)) (configuration center 1) meridianBase
      meridian_base_unit (9 / 20000) (by norm_num) (hq 1)
    rw [configuration_one, meridian_dot_b meridianBase meridian_base_unit] at h
    have hs := sqrt_half_lower (meridian_radicand_lower center center_mem_cube)
    have h' := abs_le.mp h
    linarith [h'.1]
  have hposs : ∀ i : Fin 9, 0 < dot (Thomson.lin A (y (siteIndex i))) (base i) := by
    intro i
    have hf := actual_frames i
    have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
      (base i) hf.base_unit (9 / 20000) (by norm_num) (hq (siteIndex i))
    rw [configuration_site, chart_dot_b _ _ _ hf] at h
    have hs := sqrt_half_lower (pair_radicand_lower center center_mem_cube i)
    have h' := abs_le.mp h
    linarith [h'.1]
  obtain ⟨Z, hZ⟩ : ∃ Z : Parameters, Z = assemble
      (dot (Thomson.lin A (y 1)) (meridianTangent meridianBase))
      (fun i => ![dot (Thomson.lin A (y (siteIndex i))) (tangent i),
        dot (Thomson.lin A (y (siteIndex i))) (second i)]) := ⟨_, rfl⟩
  have hZ0 : Z 0 = dot (Thomson.lin A (y 1)) (meridianTangent meridianBase) := by
    rw [hZ]
    exact assemble_zero _ _
  have hZs : ∀ i : Fin 9, siteParams Z i
      = ![dot (Thomson.lin A (y (siteIndex i))) (tangent i),
        dot (Thomson.lin A (y (siteIndex i))) (second i)] := by
    intro i
    rw [hZ]
    exact siteParams_assemble _ _ i
  refine ⟨Z, ?_, ?_⟩
  · apply params_bound Z center (19 / 20000)
    · rw [hZ0]
      have h := dot_close (Thomson.lin A (y 1)) (configuration center 1)
        (meridianTangent meridianBase)
        (meridian_tangent_unit meridianBase meridian_base_unit meridian_base_y)
        (9 / 20000) (by norm_num) (hq 1)
      rw [configuration_one, meridian_dot_t meridianBase meridian_base_unit meridian_base_y] at h
      exact le_trans h (by norm_num)
    · intro i
      have hf := actual_frames i
      have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
        (tangent i) hf.tangent_unit (9 / 20000) (by norm_num) (hq (siteIndex i))
      rw [configuration_site, chart_dot_t _ _ _ hf] at h
      rw [hZs i]
      show |dot (Thomson.lin A (y (siteIndex i))) (tangent i) - siteParams center i 0|
        ≤ 19 / 20000
      exact le_trans h (by norm_num)
    · intro i
      have hf := actual_frames i
      have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
        (second i) hf.second_unit (9 / 20000) (by norm_num) (hq (siteIndex i))
      rw [configuration_site, chart_dot_s _ _ _ hf] at h
      rw [hZs i]
      show |dot (Thomson.lin A (y (siteIndex i))) (second i) - siteParams center i 1|
        ≤ 19 / 20000
      exact le_trans h (by norm_num)
  · have e0 : Thomson.rotate A y 0 = configuration Z 0 := by
      rw [configuration_zero]
      exact hN
    have e1 : Thomson.rotate A y 1 = configuration Z 1 := by
      rw [configuration_one, hZ0]
      exact (meridian_inverse meridianBase (Thomson.lin A (y 1)) meridian_base_unit
        meridian_base_y (hqu 1) hM hpos1).symm
    have es : ∀ i : Fin 9, Thomson.rotate A y (siteIndex i) = configuration Z (siteIndex i) := by
      intro i
      rw [configuration_site, hZs i]
      exact (chart_inverse (base i) (tangent i) (second i) (Thomson.lin A (y (siteIndex i)))
        (actual_frames i) (hqu (siteIndex i)) (hposs i)).symm
    funext i
    exact forall_point (P := fun i => Thomson.rotate A y i = configuration Z i) e0 e1 es i

/-- **Chart coverage.**  Every configuration on the unit sphere that is pointwise within
`1/10000` of the chart-center configuration is an orthogonal image of a chart
configuration whose parameters are within `19/20000` of the chart center. -/
theorem chart_coverage (y : Thomson.Configuration 11) (hy : Thomson.OnUnitSphere y)
    (hclose : ∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ (1 / 10000 : ℝ) ^ 2) :
    ∃ A : Fin 3 → Fin 3 → ℝ, Thomson.ColumnsOrthonormal A ∧
      ∃ z : Parameters, (∀ j, |z j - center j| ≤ 19 / 20000)
        ∧ Thomson.rotate A y = configuration z := by
  have hu : ∀ i, (y i 0) ^ 2 + (y i 1) ^ 2 + (y i 2) ^ 2 = 1 := by
    intro i
    have h : (∑ k : Fin 3, (y i k) ^ 2) = 1 := hy i
    rw [Fin.sum_univ_three] at h
    exact h
  obtain ⟨hn0, hn1, hn2⟩ := north_bounds (y 0) (hu 0) (hclose 0)
  obtain ⟨hv1, hv0, hv2⟩ := meridian_bounds (y 1) (hclose 1)
  obtain ⟨hc, hdef⟩ := Thomson.gauge_defect (y 0) (y 1) (hu 0) (hu 1) hn0 hn1 hn2 hv1 hv0 hv2
  have hcols := Thomson.gaugeMat_cols (y 0) (y 1) (hu 0) (hu 1) hc
  have hrow := Thomson.gaugeMat_row_unit (y 0) (y 1) (hu 0) (hu 1) hc
  have hN : Thomson.lin (Thomson.gaugeMat (y 0) (y 1)) (y 0) = north :=
    Thomson.gauge_north (y 0) (y 1) (hu 0)
  have hM := (Thomson.gauge_meridian (y 0) (y 1) (hu 1) hc).1
  exact ⟨_, hcols, coverage_of_gauge _ hcols hrow hdef y hy hclose hN hM⟩

end

end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.chart_inverse
#print axioms ThomsonN11Stationarity.meridian_inverse
#print axioms ThomsonN11Stationarity.coverage_of_gauge
#print axioms ThomsonN11Stationarity.chart_coverage
