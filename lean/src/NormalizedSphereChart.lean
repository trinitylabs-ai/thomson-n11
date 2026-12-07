import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! Exact sphere charts on Fin 3 → Real. The sphere uses the coordinate
sum of squares, not the default sup norm on the function space. -/

namespace ThomsonNormalizedSphereChart
open Matrix
open scoped Matrix
noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Params := Fin 2 → ℝ

def dot (p q : Point) : ℝ := ∑ k : Fin 3, p k*q k
def sqNorm (p : Point) : ℝ := ∑ k : Fin 3, (p k)^2

lemma dot_comm (p q : Point) : dot p q=dot q p := by
  unfold dot
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

lemma sqNorm_eq_dot (p : Point) : sqNorm p=dot p p := by
  simp only [sqNorm, dot, pow_two]

lemma dot_add_left (p q r : Point) : dot (p+q) r=dot p r+dot q r := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (p q r : Point) : dot p (q+r)=dot p q+dot p r := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul_left (a : ℝ) (p q : Point) : dot (a • p) q=a*dot p q := by
  simp [dot, mul_assoc, Finset.mul_sum]
lemma dot_smul_right (a : ℝ) (p q : Point) : dot p (a • q)=a*dot p q := by
  rw [dot_comm, dot_smul_left, dot_comm q p]

lemma sqNorm_smul (a : ℝ) (p : Point) : sqNorm (a • p)=a^2*sqNorm p := by
  simp only [sqNorm_eq_dot, dot_smul_left, dot_smul_right]
  ring

structure OrthonormalFrame (base tangent second : Point) : Prop where
  base_unit : dot base base=1
  tangent_unit : dot tangent tangent=1
  second_unit : dot second second=1
  base_tangent : dot base tangent=0
  base_second : dot base second=0
  tangent_second : dot tangent second=0

def radicand (z : Params) : ℝ := 1-(z 0)^2-(z 1)^2
def chart (base tangent second : Point) (z : Params) : Point :=
  Real.sqrt (radicand z) • base+z 0 • tangent+z 1 • second

theorem chart_unit (base tangent second : Point) (h : OrthonormalFrame base tangent second)
    (z : Params) (hz : 0 ≤ radicand z) : sqNorm (chart base tangent second z)=1 := by
  have htb : dot tangent base=0 := by rw [dot_comm]; exact h.base_tangent
  have hsb : dot second base=0 := by rw [dot_comm]; exact h.base_second
  have hst : dot second tangent=0 := by rw [dot_comm]; exact h.tangent_second
  simp only [sqNorm_eq_dot, chart, dot_add_left, dot_add_right, dot_smul_left,
    dot_smul_right, h.base_unit, h.tangent_unit, h.second_unit, h.base_tangent,
    h.base_second, h.tangent_second, htb, hsb, hst, mul_one, mul_zero,
    add_zero, zero_add]
  have hs := Real.sq_sqrt hz
  unfold radicand at hs ⊢
  nlinarith

def coordinate (i : Fin 2) : Params →L[ℝ] ℝ := ContinuousLinearMap.proj i
def radicandDerivative (z : Params) : Params →L[ℝ] ℝ :=
  (-2*z 0) • coordinate 0+(-2*z 1) • coordinate 1
def radialDerivative (z : Params) : Params →L[ℝ] ℝ :=
  (1/(2*Real.sqrt (radicand z))) • radicandDerivative z
def chartDerivative (base tangent second : Point) (z : Params) : Params →L[ℝ] Point :=
  (radialDerivative z).smulRight base+(coordinate 0).smulRight tangent+
    (coordinate 1).smulRight second

theorem radicand_hasFDerivAt (z : Params) : HasFDerivAt radicand (radicandDerivative z) z := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).pow 2
  convert ((hasFDerivAt_const (c := (1 : ℝ)) (x := z)).sub h0).sub h1 using 1
  ext v
  simp [radicandDerivative, coordinate]
  ring

theorem radial_hasFDerivAt (z : Params) (hz : 0 < radicand z) :
    HasFDerivAt (fun w => Real.sqrt (radicand w)) (radialDerivative z) z := by
  exact (radicand_hasFDerivAt z).sqrt hz.ne'

theorem chart_hasFDerivAt (base tangent second : Point) (z : Params)
    (hz : 0 < radicand z) : HasFDerivAt (chart base tangent second)
      (chartDerivative base tangent second z) z := by
  exact (((radial_hasFDerivAt z hz).smul_const base).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).smul_const tangent)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).smul_const second)

theorem chartDerivative_apply (base tangent second : Point) (z v : Params)
    (hz : 0 < radicand z) : chartDerivative base tangent second z v=
      (-(z 0*v 0+z 1*v 1)/Real.sqrt (radicand z)) • base+
        v 0 • tangent+v 1 • second := by
  have hs : Real.sqrt (radicand z) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hd : radialDerivative z v=-(z 0*v 0+z 1*v 1)/Real.sqrt (radicand z) := by
    change (1/(2*Real.sqrt (radicand z)))*
      ((-2*z 0)*v 0+(-2*z 1)*v 1)=_
    field_simp [hs]
    ring
  change (radialDerivative z v) • base+v 0 • tangent+v 1 • second=_
  rw [hd]

def normalize (q : Point) : Point := (Real.sqrt (dot q q))⁻¹ • q

theorem normalize_unit (q : Point) (hq : 0 < dot q q) : dot (normalize q) (normalize q)=1 := by
  have hs : Real.sqrt (dot q q) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hsq := Real.sq_sqrt hq.le
  simp only [normalize, dot_smul_left, dot_smul_right]
  field_simp [hs]
  nlinarith

theorem normalized_cross_frame (axis q : Point) (hq : 0 < dot q q)
    (hc : 0 < dot (axis ⨯₃ q) (axis ⨯₃ q)) :
    OrthonormalFrame (normalize q) (normalize (axis ⨯₃ q))
      (normalize q ⨯₃ normalize (axis ⨯₃ q)) := by
  let b := normalize q
  let t := normalize (axis ⨯₃ q)
  have hb : dot b b=1 := normalize_unit q hq
  have ht : dot t t=1 := normalize_unit (axis ⨯₃ q) hc
  have hqt : dot q (axis ⨯₃ q)=0 := dot_cross_self axis q
  have hbt : dot b t=0 := by
    simp only [b, t, normalize, dot_smul_left, dot_smul_right, hqt, mul_zero]
  have htb : dot t b=0 := by rw [dot_comm]; exact hbt
  refine ⟨hb, ht, ?_, hbt, ?_, ?_⟩
  · change (b ⨯₃ t) ⬝ᵥ (b ⨯₃ t)=1
    rw [cross_dot_cross]
    change dot b b*dot t t-dot b t*dot t b=1
    rw [hb, ht, hbt, htb]
    norm_num
  · exact dot_self_cross b t
  · exact dot_cross_self b t

def meridianTangent (base : Point) : Point := ![-base 2, 0, base 0]

theorem meridian_tangent_orthogonal (base : Point) : dot base (meridianTangent base)=0 := by
  norm_num [dot, meridianTangent, Fin.sum_univ_succ]
  ring

theorem meridian_tangent_unit (base : Point) (hb : dot base base=1) (hy : base 1=0) :
    dot (meridianTangent base) (meridianTangent base)=1 := by
  norm_num [dot, meridianTangent, Fin.sum_univ_succ] at *
  nlinarith

def meridianChart (base : Point) (a : ℝ) : Point :=
  Real.sqrt (1-a^2) • base+a • meridianTangent base

theorem meridianChart_unit (base : Point) (hb : dot base base=1) (hy : base 1=0)
    (a : ℝ) (ha : 0 ≤ 1-a^2) : sqNorm (meridianChart base a)=1 := by
  have ht := meridian_tangent_unit base hb hy
  have hbt := meridian_tangent_orthogonal base
  have htb : dot (meridianTangent base) base=0 := by rw [dot_comm]; exact hbt
  simp only [sqNorm_eq_dot, meridianChart, dot_add_left, dot_add_right,
    dot_smul_left, dot_smul_right, hb, ht, hbt, htb, mul_one, mul_zero,
    add_zero, zero_add]
  nlinarith [Real.sq_sqrt ha]

theorem meridianChart_hasDerivAt (base : Point) (a : ℝ) (ha : 0 < 1-a^2) :
    HasDerivAt (meridianChart base)
      ((-a/Real.sqrt (1-a^2)) • base+meridianTangent base) a := by
  have hs : Real.sqrt (1-a^2) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt (1-x^2)) (-a/Real.sqrt (1-a^2)) a := by
    convert (((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).pow 2)).sqrt ha.ne') using 1 <;>
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq] <;>
      field_simp [hs] <;> ring
  simpa only [meridianChart, one_smul] using
    (hd.smul_const base).add ((hasDerivAt_id a).smul_const (meridianTangent base))

end
end ThomsonNormalizedSphereChart

#print axioms ThomsonNormalizedSphereChart.chart_unit
#print axioms ThomsonNormalizedSphereChart.chart_hasFDerivAt
#print axioms ThomsonNormalizedSphereChart.chartDerivative_apply
#print axioms ThomsonNormalizedSphereChart.normalize_unit
#print axioms ThomsonNormalizedSphereChart.normalized_cross_frame
#print axioms ThomsonNormalizedSphereChart.meridianChart_unit
#print axioms ThomsonNormalizedSphereChart.meridianChart_hasDerivAt
#check ThomsonNormalizedSphereChart.chart_hasFDerivAt
#check ThomsonNormalizedSphereChart.normalized_cross_frame
