import Mathlib
import N11ChartCoverage
import GaugeFrameEstimateWide

/-!
# Chart coverage near the N=11 chart center, radius 1/2000

`chart_coverage_wide`: an eleven-point configuration on the unit sphere that is
within `1/2000` (Euclidean distance, point by point) of the chart-center
configuration is, after an orthogonal map, of the form `configuration z` with
`z` within `9/4000` of the chart center in every coordinate.  Since
`9/4000 < 47/20000`, such a `z` lies in the cube of Codex leaf 450.

`coverage_of_gauge_gen` is `coverage_of_gauge` with the two radii as parameters.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart
open scoped Matrix

noncomputable section

theorem north_bounds_gen (δ : ℝ) (hδ : 0 ≤ δ) (n : Point)
    (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (h : Thomson.sqDistance n (configuration center 0) ≤ δ ^ 2) :
    |n 0| ≤ δ ∧ |n 1| ≤ δ ∧ 2 - 2 * n 2 ≤ δ ^ 2 := by
  have h' : (n 0 - 0) ^ 2 + (n 1 - 0) ^ 2 + (n 2 - 1) ^ 2 ≤ δ ^ 2 := by
    simp only [Thomson.sqDistance, Fin.sum_univ_three] at h
    exact h
  have s0 := sq_nonneg (n 0)
  have s1 := sq_nonneg (n 1)
  have s2 := sq_nonneg (n 2 - 1)
  refine ⟨abs_le_of_sq (by nlinarith) hδ, abs_le_of_sq (by nlinarith) hδ, ?_⟩
  nlinarith

theorem meridian_bounds_gen (δ : ℝ) (hδ : 0 ≤ δ) (v : Point)
    (h : Thomson.sqDistance v (configuration center 1) ≤ δ ^ 2) :
    |v 1| ≤ δ ∧ 9 / 10 - δ ≤ v 0 ∧ |v 2| ≤ 1 / 5 + δ := by
  simp only [Thomson.sqDistance, Fin.sum_univ_three] at h
  rw [center_meridian_y] at h
  have hx := center_meridian_x
  have hz := abs_le.mp center_meridian_z
  have s0 := sq_nonneg (v 0 - configuration center 1 0)
  have s1 := sq_nonneg (v 1 - 0)
  have s2 := sq_nonneg (v 2 - configuration center 1 2)
  have b0 : |v 0 - configuration center 1 0| ≤ δ := abs_le_of_sq (by linarith) hδ
  have b1 : |v 1 - 0| ≤ δ := abs_le_of_sq (by linarith) hδ
  have b2 : |v 2 - configuration center 1 2| ≤ δ := abs_le_of_sq (by linarith) hδ
  rw [sub_zero] at b1
  have c0 := abs_le.mp b0
  have c2 := abs_le.mp b2
  refine ⟨b1, by linarith [c0.1], ?_⟩
  rw [abs_le]
  constructor <;> linarith [c2.1, c2.2, hz.1, hz.2]

/-- `coverage_of_gauge` with the radii as parameters: closeness `δ`, gauge defect `ε²`,
and `δ + ε ≤ 1/2`.  The chart parameters are within `δ + ε` of the chart center. -/
theorem coverage_of_gauge_gen (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hρ : δ + ε ≤ 1 / 2)
    (A : Fin 3 → Fin 3 → ℝ) (hcols : Thomson.ColumnsOrthonormal A)
    (hrow : ∀ k : Fin 3, (A k 0) ^ 2 + (A k 1) ^ 2 + (A k 2) ^ 2 = 1)
    (hdef : (2 - 2 * A 0 0) + (2 - 2 * A 1 1) + (2 - 2 * A 2 2) ≤ ε ^ 2)
    (y : Thomson.Configuration 11) (hy : Thomson.OnUnitSphere y)
    (hclose : ∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ δ ^ 2)
    (hN : Thomson.lin A (y 0) = north) (hM : Thomson.lin A (y 1) 1 = 0) :
    ∃ z : Parameters, (∀ j, |z j - center j| ≤ δ + ε)
      ∧ Thomson.rotate A y = configuration z := by
  have hρ0 : 0 ≤ δ + ε := add_nonneg hδ hε
  have hq : ∀ i, Thomson.sqDistance (Thomson.lin A (y i)) (configuration center i)
      ≤ (δ + ε) ^ 2 := fun i =>
    Thomson.near_identity A hcols hrow (configuration center i) (y i) (center_unit i)
      δ ε hδ hε (hclose i) hdef
  have hqu : ∀ i, dot (Thomson.lin A (y i)) (Thomson.lin A (y i)) = 1 := by
    intro i
    have h := Thomson.sqNorm_lin A hcols (y i)
    have h1 : (∑ k : Fin 3, (y i k) ^ 2) = 1 := hy i
    rw [h1, Fin.sum_univ_three] at h
    rw [dot_self_eq]
    exact h
  have hpos1 : 0 < dot (Thomson.lin A (y 1)) meridianBase := by
    have h := dot_close (Thomson.lin A (y 1)) (configuration center 1) meridianBase
      meridian_base_unit (δ + ε) hρ0 (hq 1)
    rw [configuration_one, meridian_dot_b meridianBase meridian_base_unit] at h
    have hs := sqrt_half_lower (meridian_radicand_lower center center_mem_cube)
    have h' := abs_le.mp h
    linarith [h'.1]
  have hposs : ∀ i : Fin 9, 0 < dot (Thomson.lin A (y (siteIndex i))) (base i) := by
    intro i
    have hf := actual_frames i
    have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
      (base i) hf.base_unit (δ + ε) hρ0 (hq (siteIndex i))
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
  · apply params_bound Z center (δ + ε)
    · rw [hZ0]
      have h := dot_close (Thomson.lin A (y 1)) (configuration center 1)
        (meridianTangent meridianBase)
        (meridian_tangent_unit meridianBase meridian_base_unit meridian_base_y)
        (δ + ε) hρ0 (hq 1)
      rw [configuration_one, meridian_dot_t meridianBase meridian_base_unit meridian_base_y] at h
      exact h
    · intro i
      have hf := actual_frames i
      have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
        (tangent i) hf.tangent_unit (δ + ε) hρ0 (hq (siteIndex i))
      rw [configuration_site, chart_dot_t _ _ _ hf] at h
      rw [hZs i]
      show |dot (Thomson.lin A (y (siteIndex i))) (tangent i) - siteParams center i 0| ≤ δ + ε
      exact h
    · intro i
      have hf := actual_frames i
      have h := dot_close (Thomson.lin A (y (siteIndex i))) (configuration center (siteIndex i))
        (second i) hf.second_unit (δ + ε) hρ0 (hq (siteIndex i))
      rw [configuration_site, chart_dot_s _ _ _ hf] at h
      rw [hZs i]
      show |dot (Thomson.lin A (y (siteIndex i))) (second i) - siteParams center i 1| ≤ δ + ε
      exact h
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

/-- **Chart coverage, radius 1/2000.**  Every configuration on the unit sphere that is
pointwise within `1/2000` of the chart-center configuration is an orthogonal image of a
chart configuration whose parameters are within `9/4000` of the chart center. -/
theorem chart_coverage_wide (y : Thomson.Configuration 11) (hy : Thomson.OnUnitSphere y)
    (hclose : ∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ (1 / 2000 : ℝ) ^ 2) :
    ∃ A : Fin 3 → Fin 3 → ℝ, Thomson.ColumnsOrthonormal A ∧
      ∃ z : Parameters, (∀ j, |z j - center j| ≤ 9 / 4000)
        ∧ Thomson.rotate A y = configuration z := by
  have hu : ∀ i, (y i 0) ^ 2 + (y i 1) ^ 2 + (y i 2) ^ 2 = 1 := by
    intro i
    have h : (∑ k : Fin 3, (y i k) ^ 2) = 1 := hy i
    rw [Fin.sum_univ_three] at h
    exact h
  obtain ⟨hn0, hn1, hn2⟩ := north_bounds_gen (1 / 2000) (by norm_num) (y 0) (hu 0) (hclose 0)
  obtain ⟨hv1, hv0, hv2⟩ := meridian_bounds_gen (1 / 2000) (by norm_num) (y 1) (hclose 1)
  obtain ⟨hc, hdef⟩ :=
    Thomson.gauge_defect_wide (y 0) (y 1) (hu 0) (hu 1) hn0 hn1 hn2 hv1 hv0 hv2
  have hcols := Thomson.gaugeMat_cols (y 0) (y 1) (hu 0) (hu 1) hc
  have hrow := Thomson.gaugeMat_row_unit (y 0) (y 1) (hu 0) (hu 1) hc
  have hN : Thomson.lin (Thomson.gaugeMat (y 0) (y 1)) (y 0) = north :=
    Thomson.gauge_north (y 0) (y 1) (hu 0)
  have hM := (Thomson.gauge_meridian (y 0) (y 1) (hu 1) hc).1
  obtain ⟨z, hz, hrot⟩ := coverage_of_gauge_gen (1 / 2000) (7 / 4000) (by norm_num)
    (by norm_num) (by norm_num) _ hcols hrow hdef y hy hclose hN hM
  exact ⟨_, hcols, z, fun j => le_trans (hz j) (by norm_num), hrot⟩

end

end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.coverage_of_gauge_gen
#print axioms ThomsonN11Stationarity.chart_coverage_wide
