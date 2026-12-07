import Mathlib
import N11ChartAdmissibility
import SphereStationarity
import FirstVariationLinear

/-!
# First derivative of the N=11 chart energy along parameter lines

`ThomsonN11ChartData.configuration z` is the actual eleven-point configuration
of the root-327 chart.  For a parameter velocity `u`, `chartVelocity z u` is
the velocity of the eleven points, and the energy along the parameter line
`t ↦ z + t u` has derivative `forceFirstVariation (configuration z)
(chartVelocity z u)` at `t = 0`, for every `z` in the chart cube.

No numerical certificate is used beyond the frozen chart data of
`N11ChartData.lean`.  Written by Claude (advisory).
No `sorry` or new `axiom` occurs in this file.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart
open ThomsonStationarity
open scoped Matrix
noncomputable section

theorem configuration_zero (z : Parameters) : configuration z 0 = north := rfl

theorem configuration_one (z : Parameters) :
    configuration z 1 = meridianChart meridianBase (z 0) := rfl

theorem configuration_site (z : Parameters) (i : Fin 9) :
    configuration z (siteIndex i)
      = chart (base i) (tangent i) (second i) (siteParams z i) := by
  fin_cases i <;> rfl

/-- Case analysis over the eleven points: north, the meridian point and the
nine chart sites. -/
theorem forall_point {P : Fin 11 → Prop} (h0 : P 0) (h1 : P 1)
    (hs : ∀ i : Fin 9, P (siteIndex i)) : ∀ j : Fin 11, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact hs 6
  · exact hs 7
  · exact hs 8

/-- Velocity of the eleven points when the chart parameters move with velocity `u`. -/
def chartVelocity (z u : Parameters) (j : Fin 11) : Point := match j.val with
  | 0 => 0
  | 1 => u 0 • ((-(z 0) / Real.sqrt (1 - (z 0) ^ 2)) • meridianBase
      + meridianTangent meridianBase)
  | 2 => chartDerivative (base 0) (tangent 0) (second 0) (siteParams z 0) (siteParams u 0)
  | 3 => chartDerivative (base 1) (tangent 1) (second 1) (siteParams z 1) (siteParams u 1)
  | 4 => chartDerivative (base 2) (tangent 2) (second 2) (siteParams z 2) (siteParams u 2)
  | 5 => chartDerivative (base 3) (tangent 3) (second 3) (siteParams z 3) (siteParams u 3)
  | 6 => chartDerivative (base 4) (tangent 4) (second 4) (siteParams z 4) (siteParams u 4)
  | 7 => chartDerivative (base 5) (tangent 5) (second 5) (siteParams z 5) (siteParams u 5)
  | 8 => chartDerivative (base 6) (tangent 6) (second 6) (siteParams z 6) (siteParams u 6)
  | 9 => chartDerivative (base 7) (tangent 7) (second 7) (siteParams z 7) (siteParams u 7)
  | _ => chartDerivative (base 8) (tangent 8) (second 8) (siteParams z 8) (siteParams u 8)

theorem chartVelocity_zero (z u : Parameters) : chartVelocity z u 0 = 0 := rfl

theorem chartVelocity_one (z u : Parameters) :
    chartVelocity z u 1
      = u 0 • ((-(z 0) / Real.sqrt (1 - (z 0) ^ 2)) • meridianBase
          + meridianTangent meridianBase) := rfl

theorem chartVelocity_site (z u : Parameters) (i : Fin 9) :
    chartVelocity z u (siteIndex i)
      = chartDerivative (base i) (tangent i) (second i) (siteParams z i) (siteParams u i) := by
  fin_cases i <;> rfl

theorem siteParams_line (z u : Parameters) (t : ℝ) (i : Fin 9) :
    siteParams (z + t • u) i = siteParams z i + t • siteParams u i := by
  ext c
  fin_cases c <;> simp [siteParams]

theorem siteParams_line_hasDerivAt (z u : Parameters) (i : Fin 9) :
    HasDerivAt (fun t : ℝ => siteParams (z + t • u) i) (siteParams u i) 0 := by
  have h : HasDerivAt (fun t : ℝ => siteParams z i + t • siteParams u i)
      ((1 : ℝ) • siteParams u i) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const (siteParams u i)).const_add (siteParams z i)
  rw [one_smul] at h
  have he : (fun t : ℝ => siteParams (z + t • u) i)
      = fun t : ℝ => siteParams z i + t • siteParams u i := by
    funext t
    exact siteParams_line z u t i
  rw [he]
  exact h

/-- Every coordinate of every point is differentiable along a parameter line,
with derivative given by `chartVelocity`. -/
theorem configuration_line_hasDerivAt (z u : Parameters) (hz : InCube z) :
    ∀ (j : Fin 11) (k : Fin 3),
      HasDerivAt (fun t : ℝ => configuration (z + t • u) j k) (chartVelocity z u j k) 0 := by
  apply forall_point (P := fun j => ∀ k : Fin 3,
    HasDerivAt (fun t : ℝ => configuration (z + t • u) j k) (chartVelocity z u j k) 0)
  · intro k
    simp only [configuration_zero, chartVelocity_zero]
    exact hasDerivAt_const (0 : ℝ) (north k)
  · intro k
    simp only [configuration_one, chartVelocity_one]
    have ha : 0 < 1 - (z 0) ^ 2 := lt_trans (by norm_num) (meridian_radicand_lower z hz)
    have hin : HasDerivAt (fun t : ℝ => (z + t • u) 0) (u 0) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (u 0)).const_add (z 0)
      simpa using h
    have hout : HasDerivAt (meridianChart meridianBase)
        ((-(z 0) / Real.sqrt (1 - (z 0) ^ 2)) • meridianBase + meridianTangent meridianBase)
        ((z + (0 : ℝ) • u) 0) := by
      have h0 : (z + (0 : ℝ) • u) 0 = z 0 := by simp
      rw [h0]
      exact meridianChart_hasDerivAt meridianBase (z 0) ha
    have hcomp := HasDerivAt.scomp (0 : ℝ) hout hin
    exact (hasDerivAt_pi.mp hcomp) k
  · intro i k
    simp only [configuration_site, chartVelocity_site]
    have hr : 0 < radicand (siteParams z i) :=
      lt_trans (by norm_num) (pair_radicand_lower z hz i)
    have hout : HasFDerivAt (chart (base i) (tangent i) (second i))
        (chartDerivative (base i) (tangent i) (second i) (siteParams z i))
        (siteParams (z + (0 : ℝ) • u) i) := by
      have h0 : siteParams (z + (0 : ℝ) • u) i = siteParams z i := by
        rw [siteParams_line]
        simp
      rw [h0]
      exact chart_hasFDerivAt (base i) (tangent i) (second i) (siteParams z i) hr
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hout (siteParams_line_hasDerivAt z u i)
    exact (hasDerivAt_pi.mp hcomp) k

/-- First derivative of the chart energy along a parameter line. -/
theorem chartEnergy_line_hasDerivAt (z u : Parameters) (hz : InCube z) :
    HasDerivAt (fun t : ℝ => Thomson.energy (configuration (z + t • u)))
      (forceFirstVariation (configuration z) (chartVelocity z u)) 0 := by
  have h0 : z + (0 : ℝ) • u = z := by simp
  have hpos : ∀ i j : Fin 11, i ≠ j →
      0 < Thomson.sqDistance (configuration (z + (0 : ℝ) • u) i)
        (configuration (z + (0 : ℝ) • u) j) := by
    intro i j hij
    rw [h0]
    exact Thomson.sqDistance_pos (configuration_noCollisions z hz i j hij)
  have h := energy_hasDeriv (fun s : ℝ => configuration (z + s • u)) (chartVelocity z u) 0
    (configuration_line_hasDerivAt z u hz) hpos
  simpa only [h0] using h

end
end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.chartEnergy_line_hasDerivAt
