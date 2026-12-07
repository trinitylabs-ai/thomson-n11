import Mathlib
import N11ChartFirstDerivative

/-!
# Gauge completeness of the N=11 chart

The root-327 chart fixes point 0 at the north pole and point 1 on a meridian;
the other nine points have two parameters each (19 parameters).  This file
proves that nothing is lost by this gauge fixing at first order:

every velocity that is tangent to the product of spheres at a chart
configuration is a chart velocity plus an infinitesimal rotation.

Consequently a critical point of the chart energy is stationary for ALL
tangent velocities (`stationary_of_chartCritical`).

No numerical certificate is used beyond the frozen chart data.  The meridian
point has positive x coordinate on the whole chart cube (`meridian_x_positive`).
Written by Claude (advisory).  No `sorry` or new `axiom` occurs in this file.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart
open ThomsonStationarity
open scoped Matrix
noncomputable section

theorem dot_sub_right (p q r : Point) : dot p (q - r) = dot p q - dot p r := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem chartDot_cross_self (ω p : Point) : dot p (ω ⨯₃ p) = 0 := by
  rw [cross_apply]
  simp only [dot, Fin.sum_univ_three]
  show p 0 * (ω 1 * p 2 - ω 2 * p 1) + p 1 * (ω 2 * p 0 - ω 0 * p 2)
    + p 2 * (ω 0 * p 1 - ω 1 * p 0) = 0
  ring

/-- An orthonormal frame of `ℝ³` is complete. -/
theorem frame_expansion (b t s w : Point) (h : OrthonormalFrame b t s) :
    w = dot w b • b + dot w t • t + dot w s • s := by
  have hbb := h.base_unit
  have htt := h.tangent_unit
  have hss := h.second_unit
  have hbt := h.base_tangent
  have hbs := h.base_second
  have hts := h.tangent_second
  simp only [dot, Fin.sum_univ_three] at hbb htt hss hbt hbs hts
  have h1 : (Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ)
      * (Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ).transpose = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination hbb | linear_combination htt | linear_combination hss
        | linear_combination hbt | linear_combination hbs | linear_combination hts
  have h2 : (Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ).transpose
      * (Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    mul_eq_one_comm.mp h1
  have key : (Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ).transpose
      *ᵥ ((Matrix.of ![b, t, s] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  funext l
  have hl := congrFun key l
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hl
  simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-1 : ℝ) * hl

/-- North pole: a tangent velocity at the north pole is an infinitesimal
rotation with prescribed first two axis components. -/
theorem north_split (v0 : Point) (hv : dot north v0 = 0) (ω : Fin 3 → ℝ)
    (h0 : ω 0 = -(v0 1)) (h1 : ω 1 = v0 0) : v0 = ω ⨯₃ north := by
  have e0 : north 0 = 0 := rfl
  have e1 : north 1 = 0 := rfl
  have e2 : north 2 = 1 := rfl
  have h2 : v0 2 = 0 := by
    have h := hv
    simp only [dot, Fin.sum_univ_three] at h
    rw [e0, e1, e2] at h
    linarith
  rw [cross_apply]
  funext k
  fin_cases k
  · show v0 0 = ω 1 * north 2 - ω 2 * north 1
    rw [e1, e2, h1]
    ring
  · show v0 1 = ω 2 * north 0 - ω 0 * north 2
    rw [e0, e2, h0]
    ring
  · show v0 2 = ω 0 * north 1 - ω 1 * north 0
    rw [e0, e1, h2]
    ring

/-- Chart site: a tangent velocity at a chart point is a chart velocity. -/
theorem site_split (b t s : Point) (hf : OrthonormalFrame b t s) (ζ : Params)
    (hr : 0 < radicand ζ) (w : Point) (hw : dot (chart b t s ζ) w = 0) :
    w = chartDerivative b t s ζ ![dot w t, dot w s] := by
  have hs : 0 < Real.sqrt (radicand ζ) := Real.sqrt_pos.mpr hr
  have h1 : Real.sqrt (radicand ζ) * dot w b + ζ 0 * dot w t + ζ 1 * dot w s = 0 := by
    have h := hw
    unfold chart at h
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left] at h
    rw [dot_comm b w, dot_comm t w, dot_comm s w] at h
    exact h
  have hwb : dot w b = -(ζ 0 * dot w t + ζ 1 * dot w s) / Real.sqrt (radicand ζ) := by
    rw [eq_div_iff hs.ne']
    linear_combination h1
  rw [chartDerivative_apply b t s ζ _ hr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hwb]
  exact frame_expansion b t s w hf

/-- Meridian point: a tangent velocity with vanishing y component is a
multiple of the meridian direction (division-free form). -/
theorem meridian_split (b : Point) (hb : dot b b = 1) (hy : b 1 = 0) (a : ℝ)
    (ha : 0 < 1 - a ^ 2) (w : Point) (hw : dot (meridianChart b a) w = 0)
    (hwy : w 1 = 0) :
    w = (-(w 0) * meridianChart b a 2 + w 2 * meridianChart b a 0)
          • ((-a) • b + Real.sqrt (1 - a ^ 2) • meridianTangent b) := by
  have hmt0 : meridianTangent b 0 = -b 2 := rfl
  have hmt1 : meridianTangent b 1 = 0 := rfl
  have hmt2 : meridianTangent b 2 = b 0 := rfl
  have hmc : ∀ k : Fin 3, meridianChart b a k
      = Real.sqrt (1 - a ^ 2) * b k + a * meridianTangent b k := fun _ => rfl
  have hr2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.le
  have hb2 : b 0 ^ 2 + b 2 ^ 2 = 1 := by
    have h := hb
    simp only [dot, Fin.sum_univ_three] at h
    rw [hy] at h
    linear_combination h
  have hw' : (Real.sqrt (1 - a ^ 2) * b 0 - a * b 2) * w 0
      + (Real.sqrt (1 - a ^ 2) * b 2 + a * b 0) * w 2 = 0 := by
    have h := hw
    simp only [dot, Fin.sum_univ_three] at h
    rw [hmc 0, hmc 1, hmc 2, hmt0, hmt1, hmt2, hy, hwy] at h
    linear_combination h
  funext k
  fin_cases k
  · show w 0 = (-(w 0) * meridianChart b a 2 + w 2 * meridianChart b a 0)
        * (-a * b 0 + Real.sqrt (1 - a ^ 2) * meridianTangent b 0)
    rw [hmc 2, hmc 0, hmt0, hmt2]
    linear_combination (Real.sqrt (1 - a ^ 2) * b 0 - a * b 2) * hw'
      - w 0 * (b 0 ^ 2 + b 2 ^ 2) * hr2 - w 0 * hb2
  · show w 1 = (-(w 0) * meridianChart b a 2 + w 2 * meridianChart b a 0)
        * (-a * b 1 + Real.sqrt (1 - a ^ 2) * meridianTangent b 1)
    rw [hmt1, hy, hwy]
    ring
  · show w 2 = (-(w 0) * meridianChart b a 2 + w 2 * meridianChart b a 0)
        * (-a * b 2 + Real.sqrt (1 - a ^ 2) * meridianTangent b 2)
    rw [hmc 2, hmc 0, hmt0, hmt2]
    linear_combination (Real.sqrt (1 - a ^ 2) * b 2 + a * b 0) * hw'
      - w 2 * (b 0 ^ 2 + b 2 ^ 2) * hr2 - w 2 * hb2

theorem meridian_scale (b mt : Point) (a r s : ℝ) (hr : r ≠ 0) :
    (r * s) • ((-a / r) • b + mt) = s • ((-a) • b + r • mt) := by
  have h : r * (-a / r) = -a := by
    field_simp
  funext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination (s * b k) * h

/-- Chart parameters assembled from the meridian parameter and the nine site
parameters. -/
def assemble (a : ℝ) (η : Fin 9 → Params) : Parameters := fun j =>
  if h : j.val = 0 then a
  else η ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩ ⟨(j.val - 1) % 2, by omega⟩

theorem assemble_zero (a : ℝ) (η : Fin 9 → Params) : assemble a η 0 = a := rfl

theorem siteParams_assemble (a : ℝ) (η : Fin 9 → Params) (i : Fin 9) :
    siteParams (assemble a η) i = η i := by
  ext c
  fin_cases i <;> fin_cases c <;> rfl

/-- Every tangent velocity at a chart configuration is a chart velocity plus
an infinitesimal rotation. -/
theorem tangent_split (z : Parameters) (hz : InCube z) (hP : configuration z 1 0 ≠ 0)
    (v : Fin 11 → Point) (hv : TangentVelocities (configuration z) v) :
    ∃ (u : Parameters) (ω : Fin 3 → ℝ),
      v = chartVelocity z u + Thomson.rotationField ω (configuration z) := by
  obtain ⟨ω, hω0, hω1, hω2⟩ : ∃ ω : Fin 3 → ℝ, ω 0 = -(v 0 1) ∧ ω 1 = v 0 0 ∧
      ω 2 = (v 1 1 - v 0 1 * configuration z 1 2) / configuration z 1 0 :=
    ⟨![-(v 0 1), v 0 0, (v 1 1 - v 0 1 * configuration z 1 2) / configuration z 1 0],
      rfl, rfl, rfl⟩
  have hwdot : ∀ j : Fin 11,
      dot (configuration z j) (v j - ω ⨯₃ configuration z j) = 0 := by
    intro j
    rw [dot_sub_right, chartDot_cross_self, sub_zero]
    exact hv j
  have ha : 0 < 1 - (z 0) ^ 2 := lt_trans (by norm_num) (meridian_radicand_lower z hz)
  have hr : Real.sqrt (1 - (z 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  obtain ⟨u, hu0, hus⟩ : ∃ u : Parameters,
      u 0 = Real.sqrt (1 - (z 0) ^ 2) *
          (-((v 1 - ω ⨯₃ configuration z 1) 0) * configuration z 1 2
            + (v 1 - ω ⨯₃ configuration z 1) 2 * configuration z 1 0) ∧
      ∀ i : Fin 9, siteParams u i =
        ![dot (v (siteIndex i) - ω ⨯₃ configuration z (siteIndex i)) (tangent i),
          dot (v (siteIndex i) - ω ⨯₃ configuration z (siteIndex i)) (second i)] :=
    ⟨assemble _ _, assemble_zero _ _, siteParams_assemble _ _⟩
  refine ⟨u, ω, ?_⟩
  funext j
  revert j
  apply forall_point
  · show v 0 = chartVelocity z u 0 + ω ⨯₃ configuration z 0
    rw [chartVelocity_zero, zero_add, configuration_zero]
    exact north_split (v 0) (hv 0) ω hω0 hω1
  · show v 1 = chartVelocity z u 1 + ω ⨯₃ configuration z 1
    have hWy : (v 1 - ω ⨯₃ configuration z 1) 1 = 0 := by
      have hc : (ω ⨯₃ configuration z 1) 1
          = ω 2 * configuration z 1 0 - ω 0 * configuration z 1 2 := by
        rw [cross_apply]
        rfl
      show v 1 1 - (ω ⨯₃ configuration z 1) 1 = 0
      rw [hc, hω2, hω0]
      field_simp
      ring
    have hsplit : (v 1 - ω ⨯₃ configuration z 1)
        = (-((v 1 - ω ⨯₃ configuration z 1) 0) * configuration z 1 2
            + (v 1 - ω ⨯₃ configuration z 1) 2 * configuration z 1 0)
          • ((-(z 0)) • meridianBase
            + Real.sqrt (1 - (z 0) ^ 2) • meridianTangent meridianBase) :=
      meridian_split meridianBase meridian_base_unit meridian_base_y (z 0) ha
        (v 1 - ω ⨯₃ configuration z 1) (hwdot 1) hWy
    rw [chartVelocity_one, hu0, meridian_scale _ _ _ _ _ hr, ← hsplit]
    exact (sub_add_cancel (v 1) _).symm
  · intro i
    show v (siteIndex i)
      = chartVelocity z u (siteIndex i) + ω ⨯₃ configuration z (siteIndex i)
    have hrad : 0 < radicand (siteParams z i) :=
      lt_trans (by norm_num) (pair_radicand_lower z hz i)
    have hw := hwdot (siteIndex i)
    rw [configuration_site] at hw
    rw [chartVelocity_site, hus i, configuration_site]
    have hsplit := site_split (base i) (tangent i) (second i) (actual_frames i)
      (siteParams z i) hrad _ hw
    rw [← hsplit]
    exact (sub_add_cancel (v (siteIndex i)) _).symm

/-- A chart critical point: the first variation vanishes on every chart velocity. -/
def ChartCritical (z : Parameters) : Prop :=
  ∀ u : Parameters, forceFirstVariation (configuration z) (chartVelocity z u) = 0

/-- At a chart critical point the energy has zero derivative along every
parameter line. -/
theorem ChartCritical.line_hasDerivAt {z : Parameters} (hcrit : ChartCritical z)
    (hz : InCube z) (u : Parameters) :
    HasDerivAt (fun t : ℝ => Thomson.energy (configuration (z + t • u))) 0 0 := by
  have h := chartEnergy_line_hasDerivAt z u hz
  rw [hcrit u] at h
  exact h

theorem hint_squared_norm_upper (i : Fin 11) :
    dot (hint i) (hint i) ≤ (1001/1000 : ℝ) ^ 2 := by
  fin_cases i <;> norm_num [hint, dot, Fin.sum_univ_succ, Matrix.cons_val_two]

/-- The meridian point keeps a positive x coordinate on the whole chart cube. -/
theorem meridian_x_positive (z : Parameters) (hz : InCube z) : 0 < configuration z 1 0 := by
  have hd := configuration_displacement z hz 1 0
  have href : (1/2 : ℝ) < reference 1 0 := by
    have hpos : 0 < dot (hint 1) (hint 1) := hint_norm_positive 1
    have hs : 0 < Real.sqrt (dot (hint 1) (hint 1)) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (dot (hint 1) (hint 1)) ^ 2 = dot (hint 1) (hint 1) :=
      Real.sq_sqrt hpos.le
    have hup := hint_squared_norm_upper 1
    have hsle : Real.sqrt (dot (hint 1) (hint 1)) ≤ 1001/1000 := by
      by_contra h
      push_neg at h
      nlinarith
    have hx : (98/100 : ℝ) ≤ hint 1 0 := by
      show (98/100 : ℝ) ≤ (71029018171084199/72057594037927936 : ℝ)
      norm_num
    have heq : reference 1 0 = (Real.sqrt (dot (hint 1) (hint 1)))⁻¹ * hint 1 0 := rfl
    rw [heq, inv_mul_eq_div, lt_div_iff₀ hs]
    linarith
  have h := abs_lt.mp hd
  linarith [h.1]

/-- Gauge completeness: a critical point of the chart energy in the chart cube
is stationary on the product of spheres, for all tangent velocities. -/
theorem stationary_of_chartCritical (z : Parameters) (hz : InCube z)
    (hcrit : ChartCritical z) : Thomson.Stationary (configuration z) := by
  apply Thomson.stationary_of_split
  intro v hv
  obtain ⟨u, ω, huv⟩ := tangent_split z hz (meridian_x_positive z hz).ne' v hv
  exact ⟨chartVelocity z u, ω, hcrit u, huv⟩

end
end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.meridian_x_positive
#print axioms ThomsonN11Stationarity.tangent_split
#print axioms ThomsonN11Stationarity.stationary_of_chartCritical
