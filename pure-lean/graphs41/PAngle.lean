import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
open Real Set
namespace PAngle
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

-- Positive derivative on [0,1] and zero initial value.
private lemma pos (f g : ℝ → ℝ) (h : ∀ t : ℝ, HasDerivAt f (g t) t)
    (e : f 0 = 0) (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) :
    ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := by
  have m : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
    · exact fun t _ => (h t).continuousAt.continuousWithinAt
    · exact fun t _ => (h t).hasDerivWithinAt
    · exact fun t ht => hg t (interior_subset ht)
  intro t ht
  rw [← e]
  exact m ⟨le_rfl,zero_le_one⟩ ht ht.1

private lemma cos3 (a w : ℝ) (h : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ cos (a - t*w)) :
    cos a * (1 - w^2/2) + sin a * (w - w^3/6) ≤ cos (a-w) := by
  have da (t : ℝ) : HasDerivAt (fun x => a - x*w) (-w) t := by
    simpa using ((hasDerivAt_const t a).sub ((hasDerivAt_id' t).mul_const w))
  have dc (t : ℝ) : HasDerivAt (fun x => cos (a - x*w)) (w * sin (a-t*w)) t := by
    convert (da t).cos using 1
    ring
  have ds (t : ℝ) : HasDerivAt (fun x => sin (a - x*w)) (-(w * cos (a-t*w))) t := by
    convert (da t).sin using 1
    ring
  have d3 := pos (fun t => -w^3 * (sin (a-t*w) - sin a))
    (fun t => w^4*cos (a-t*w)) (fun t => by
      convert (((ds t).sub_const (sin a)).const_mul (-w^3)) using 1
      ring) (by simp) (fun t ht => mul_nonneg (by positivity) (h t ht))
  have d2 := pos (fun t => -w^2 * (cos (a-t*w) - cos a - t*(w*sin a))) _
    (fun t => by
      convert ((((dc t).sub_const (cos a)).sub ((hasDerivAt_id' t).mul_const (w*sin a))).const_mul (-w^2)) using 1
      ring) (by simp) d3
  have d1 := pos (fun t => w * (sin (a-t*w) - sin a + t*(w*cos a) + t^2*(w^2*sin a/2))) _
    (fun t => by
      convert (((((ds t).sub_const (sin a)).add ((hasDerivAt_id' t).mul_const (w*cos a))).add
       (((hasDerivAt_id' t).pow 2).mul_const (w^2*sin a/2))).const_mul w) using 1
      norm_num
      ring) (by simp) d2
  have d0 := pos (fun t => cos (a-t*w) - cos a - t*(w*sin a) + t^2*(w^2*cos a/2) + t^3*(w^3*sin a/6)) _
    (fun t => by
      convert (((((dc t).sub_const (cos a)).sub ((hasDerivAt_id' t).mul_const (w*sin a))).add
       (((hasDerivAt_id' t).pow 2).mul_const (w^2*cos a/2))).add
       (((hasDerivAt_id' t).pow 3).mul_const (w^3*sin a/6))) using 1
      norm_num
      ring) (by simp) d1
  have hh := d0 1 ⟨zero_le_one,le_rfl⟩
  norm_num at hh
  linarith only [hh]

def cubic (p : ℝ) :=
  let w := 1047197/1000000-p
  ((2999994 - 1500000*w^2) + (6-w^2)*w*866025) / 6000000
theorem cos_lower (p : ℝ) (p0 : 3/4 ≤ p) (p1 : p ≤ 3/2) :
    cubic p ≤ cos p := by
  let w : ℝ := 1047197/1000000 - p
  have lo : -(46/100:ℝ) ≤ w := by unfold w;linarith
  have hi : w ≤ (31/100:ℝ) := by unfold w;linarith
  have hp := Real.pi_gt_d6
  have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ cos (π/3-t*w) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h0 := mul_le_mul_of_nonneg_left lo ht.1
    have h1 := mul_le_mul_of_nonneg_left hi ht.1
    constructor <;> linarith [ht.1,ht.2]
  have hc := cos3 (π/3) w step
  rw [Real.cos_pi_div_three,Real.sin_pi_div_three] at hc
  have cp : cos (π/3-w) ≤ cos p := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
    unfold w;linarith
  have sq3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have a : 0 ≤ √3/2 - 866025/1000000 := by
    nlinarith [Real.sqrt_nonneg 3]
  have b : √3/2 - 866025/1000000 ≤ 1/1000000 := by
    nlinarith [Real.sqrt_nonneg 3]
  have ws : w^2 ≤ 1 := by nlinarith
  have ww : -1 ≤ w - w^3/6 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+w by linarith) (show 0 ≤ 1-w^2/6 by nlinarith)]
  have adj := mul_nonneg a (show 0 ≤ w-w^3/6 + 1 by linarith)
  apply le_trans _ (hc.trans cp)
  change ((2999994 - 1500000*w^2) + (6-w^2)*w*866025) / 6000000 ≤ _
  linarith only [adj,b]

def low (x y : ℝ) := (2499 - 1250*(x^2+y^2))/2500
theorem finish {p x y z : ℝ}
    (p0 : 3/4 ≤ p) (p1 : p ≤ 3/2)
    (x2 : x^2 ≤ 54/1000) (y2 : y^2 ≤ 54/1000)
    (cert : z-x*y ≤ cubic p * low x y) :
    p ≤ arccos ((z-x*y)/√((1-x^2)*(1-y^2))) := by
  have l0 : 0 ≤ low x y := by unfold low; linarith
  have hh : 0 < (1-x^2)*(1-y^2) := mul_pos (by linarith) (by linarith)
  have h1 : (x^2-y^2)^2 ≤ (54/1000:ℝ)^2 := by
    nlinarith [sq_nonneg x,sq_nonneg y]
  have h2 : low x y ≤ √((1-x^2)*(1-y^2)) := by
    apply (sq_le_sq₀ l0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hh.le]
    unfold low
    linarith only [h1,x2,y2]
  have cp : 0 ≤ cos p := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [Real.pi_gt_d2])
  have h3 : (z-x*y)/√((1-x^2)*(1-y^2)) ≤ cos p := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hh)).2
    exact cert.trans (mul_le_mul (cos_lower p p0 p1) h2 l0 cp)
  have h4 := Real.arccos_le_arccos h3
  rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_gt_d2])] at h4
  exact h4
end
end PAngle
#print axioms PAngle.finish
