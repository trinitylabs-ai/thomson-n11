import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Closed tangent-circle charts from DERIVATION.md §4, in the order in seam731.py. -/
namespace Thomson.R731
open Matrix
noncomputable section

set_option maxHeartbeats 800000

def arcC (v : ℝ) : ℝ := (1-v^2)/(1+v^2)
def arcS (v : ℝ) : ℝ := 2*v/(1+v^2)
def turnC (q : Fin 4) (v : ℝ) : ℝ := ![arcC v, -arcS v, -arcC v, arcS v] q
def turnS (q : Fin 4) (v : ℝ) : ℝ := ![arcS v, arcC v, -arcS v, -arcC v] q

private theorem arc_order {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcC b ≤ arcC a ∧ arcS a ≤ arcS b := by
  have hb0 := ha.trans hab
  have hp : a*b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hb ha
    linarith only [h, hab, hb]
  unfold arcC arcS
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [pow_le_pow_left₀ ha hab 2]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hp)]

theorem arcC_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcC b ≤ arcC a := (arc_order ha hab hb).1

theorem arcS_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcS a ≤ arcS b := (arc_order ha hab hb).2

/-- Inverse of the quarter-circle parameterization, including both axes. -/
private theorem first_arc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a^2 + b^2 = 1) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ arcC v = a ∧ arcS v = b := by
  let v := b/(1+a)
  have hp : 0 < 1+a := by positivity
  have hv : v*(1+a) = b := div_mul_cancel₀ b hp.ne'
  have hid : v^2*(1+a) = 1-a := by
    apply mul_right_cancel₀ hp.ne'
    have hsq : (v*(1+a))^2 = b^2 := by rw [hv]
    linarith only [hsq,hc]
  refine ⟨v, div_nonneg hb hp.le, (div_le_iff₀ hp).mpr ?_, ?_, ?_⟩
  · nlinarith only [ha,hc,sq_nonneg a,sq_nonneg (b-1)]
  · unfold arcC
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hid]
  · unfold arcS
    apply (div_eq_iff (by positivity)).mpr
    rw [← hv]
    have hv' : v*(v^2*(1+a)) = v*(1-a) := by rw [hid]
    linarith only [hv']

/-- Four signed permutations cover the full unit circle. -/
theorem arc_cover (a b : ℝ) (hc : a^2 + b^2 = 1) :
    ∃ q : Fin 4, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ turnC q v = a ∧ turnS q v = b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · obtain ⟨v, hv, hv', hc', hs⟩ := first_arc a b ha hb hc
    exact ⟨0,v,hv,hv',hc',hs⟩
  · obtain ⟨v, hv, hv', hc', hs⟩ := first_arc (-b) a (neg_nonneg.mpr hb) ha
      (by linarith only [hc])
    refine ⟨3,v,hv,hv',hs,?_⟩
    change -arcC v = b
    rw [hc',neg_neg]
  · obtain ⟨v, hv, hv', hc', hs⟩ := first_arc b (-a) hb (neg_nonneg.mpr ha)
      (by linarith only [hc])
    refine ⟨1,v,hv,hv',?_,hc'⟩
    change -arcS v = a
    rw [hs,neg_neg]
  · obtain ⟨v, hv, hv', hc', hs⟩ := first_arc (-a) (-b) (neg_nonneg.mpr ha)
      (neg_nonneg.mpr hb) (by linarith only [hc])
    refine ⟨2,v,hv,hv',?_,?_⟩
    · change -arcC v = a
      rw [hc',neg_neg]
    · change -arcS v = b
      rw [hs,neg_neg]

private theorem row_sq {v : Fin 3 → ℝ} (hv : ∑ k, v k ^ 2 = 1) :
    v ⬝ᵥ v = 1 := by
  simpa only [dotProduct, pow_two] using hv

/-- Row orthogonality also gives column orthogonality for the square frame. -/
private theorem chart_frame (r e f x : Fin 3 → ℝ)
    (hr : r ⬝ᵥ r = 1) (he : e ⬝ᵥ e = 1) (hf : f ⬝ᵥ f = 1) (hx : x ⬝ᵥ x = 1)
    (hre : r ⬝ᵥ e = 0) (hrf : r ⬝ᵥ f = 0) (hef : e ⬝ᵥ f = 0) :
    (r ⬝ᵥ x)^2 + (e ⬝ᵥ x)^2 + (f ⬝ᵥ x)^2 = 1 ∧
    ∀ k, x k = (r ⬝ᵥ x)*r k + (e ⬝ᵥ x)*e k + (f ⬝ᵥ x)*f k := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![r,e,f]
  have hB : B * Bᵀ = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hr
    · exact hre
    · exact hrf
    · exact (dotProduct_comm e r).trans hre
    · exact he
    · exact hef
    · exact (dotProduct_comm f r).trans hrf
    · exact (dotProduct_comm f e).trans hef
    · exact hf
  have hB' : Bᵀ * B = 1 := mul_eq_one_comm.mp hB
  have hxx : Bᵀ *ᵥ (B *ᵥ x) = x := by rw [mulVec_mulVec,hB',one_mulVec]
  constructor
  · have h : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 1 := by
      calc
        _ = (x ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ x) := by rw [vecMul_transpose]
        _ = x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) := (dotProduct_mulVec ..).symm
        _ = 1 := by rw [hxx,hx]
    rw [dotProduct, Fin.sum_univ_three] at h
    simp only [pow_two]
    exact h
  · intro k
    have h := congrFun hxx.symm k
    change x k = (Bᵀ k) ⬝ᵥ (B *ᵥ x) at h
    rw [dotProduct, Fin.sum_univ_three] at h
    rw [mul_comm (r ⬝ᵥ x), mul_comm (e ⬝ᵥ x), mul_comm (f ⬝ᵥ x)]
    exact h

/-- Every site on the closed chord interval has a chart and a closed parameter.
The frame may have either orientation. -/
theorem circle_cover (r e f x : Fin 3 → ℝ) (t : ℝ)
    (hr : ∑ k, r k ^ 2 = 1) (he : ∑ k, e k ^ 2 = 1)
    (hf : ∑ k, f k ^ 2 = 1) (hx : ∑ k, x k ^ 2 = 1)
    (hre : ∑ k, r k * e k = 0) (hrf : ∑ k, r k * f k = 0)
    (hef : ∑ k, e k * f k = 0) (ht : t = ∑ k, (x k-r k)^2)
    (hl : 0.37 ≤ t) (hu : t ≤ 0.47) :
    ∃ q : Fin 4, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ ∀ k,
      x k = (1-t/2)*r k + Real.sqrt (t*(1-t/4))*(turnC q v * e k + turnS q v * f k) := by
  obtain ⟨hparseval,hrow⟩ := chart_frame r e f x (row_sq hr) (row_sq he)
    (row_sq hf) (row_sq hx) hre hrf hef
  have hdot : r ⬝ᵥ x = 1-t/2 := by
    have hch : t = (x-r) ⬝ᵥ (x-r) := by
      simpa only [dotProduct, Pi.sub_apply, pow_two] using ht
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, row_sq hr, row_sq hx,
      dotProduct_comm x r] at hch
    linarith only [hch]
  let g := Real.sqrt (t*(1-t/4))
  have hs : 0 < t*(1-t/4) := mul_pos (by linarith only [hl]) (by linarith only [hu])
  have hg : 0 < g := Real.sqrt_pos.mpr hs
  have hcircle : ((e ⬝ᵥ x)/g)^2 + ((f ⬝ᵥ x)/g)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hg.ne')]
    rw [hdot] at hparseval
    have hg2 : g^2 = t*(1-t/4) := Real.sq_sqrt hs.le
    linarith only [hparseval,hg2]
  obtain ⟨q,v,hv,hv',hC,hS⟩ := arc_cover _ _ hcircle
  have he' : turnC q v * g = e ⬝ᵥ x := (eq_div_iff hg.ne').mp hC
  have hf' : turnS q v * g = f ⬝ᵥ x := (eq_div_iff hg.ne').mp hS
  refine ⟨q,v,hv,hv',fun k => ?_⟩
  refine (hrow k).trans ?_
  rw [hdot, ← he', ← hf']
  unfold g
  ring

end
end Thomson.R731

#print axioms Thomson.R731.arcC_anti
#print axioms Thomson.R731.arcS_mono
#print axioms Thomson.R731.arc_cover
#print axioms Thomson.R731.circle_cover
#check Thomson.R731.circle_cover
