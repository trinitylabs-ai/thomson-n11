import Fan

namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Sectors Thomson.Graph18 Real
open InnerProductGeometry RealInnerProductSpace
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {p : Configuration 11} {fs : List Face} {a b c d : Idx}

/-- A degree-three vertex lies in the positive span of its three neighbours.
Only the exact turn identity and the available supporting-face bounds enter.
No convex hull assertion about the reduced configuration is assumed. -/
theorem fan_comb (hp : physical p fs) (h₁ : tri fs c a b) (h₂ : tri fs c a d)
    (h₃ : tri fs c b d) (h : ang p c a b + ang p c a d + ang p c b d = 2 * π) :
    PosComb p c a b d := by
  obtain ⟨ca,cb,ab,lt⟩ := h₁.info hp
  obtain ⟨-,cd,ad,-⟩ := h₂.info hp
  obtain ⟨-,-,bd,-⟩ := h₃.info hp
  have sum : angle (tanV p c a) (tanV p c b) =
      angle (tanV p c a) (-tanV p c d) + angle (-tanV p c d) (tanV p c b) := by
    rw [angle_neg_right,angle_neg_left,tv_angle hp.1,tv_angle hp.1,tv_angle hp.1,
      ang_comm p c d b]
    linarith only [h]
  have hm := (angle_eq_angle_add_angle_iff (neg_ne_zero.mpr (cd.ne0 hp.1))).mp sum
  rcases hm with hπ|hm
  · rw [tv_angle hp.1] at hπ
    exact (lt.ne hπ).elim
  rw [Submodule.mem_span_pair] at hm
  obtain ⟨x,y,he⟩ := hm
  let t : ℝ := x.val * dot (p c) (p a) + y.val * dot (p c) (p b) + dot (p c) (p d)
  have hc : t • pt p c = x.val • pt p a + y.val • pt p b + pt p d := by
    change x.val • tanV p c a + y.val • tanV p c b = -tanV p c d at he
    simp only [tanV] at he
    unfold t
    linear_combination (norm := module) -he
  let v : V := pt p c + pt p a + pt p b + pt p d
  have vc : 0 < ⟪v, pt p c⟫ := by
    simp only [v,inner_add_left,pt_dot,unit_dot hp.1]
    linarith only [ca.rev.1, cb.rev.1, cd.rev.1]
  have va : 0 < ⟪v, pt p a⟫ := by
    simp only [v,inner_add_left,pt_dot,unit_dot hp.1]
    linarith only [ca.1, ab.rev.1, ad.rev.1]
  have vb : 0 < ⟪v, pt p b⟫ := by
    simp only [v,inner_add_left,pt_dot,unit_dot hp.1]
    linarith only [cb.1, ab.1, bd.rev.1]
  have vd : 0 < ⟪v, pt p d⟫ := by
    simp only [v,inner_add_left,pt_dot,unit_dot hp.1]
    linarith only [cd.1, ad.1, bd.1]
  have hv := congrArg (fun q => ⟪v,q⟫) hc
  simp only [inner_add_right,real_inner_smul_right] at hv
  have ht : 0 < t := by
    apply pos_of_mul_pos_left _ vc.le
    rw [hv]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg x.property va.le)
      (mul_nonneg y.property vb.le)) vd
  refine ⟨t⁻¹*x.val,t⁻¹*y.val,t⁻¹,mul_nonneg (inv_nonneg.mpr ht.le) x.property,
    mul_nonneg (inv_nonneg.mpr ht.le) y.property,inv_nonneg.mpr ht.le,?_⟩
  have w := congrArg (fun q => t⁻¹ • q) hc
  dsimp only at w
  rwa [inv_smul_smul₀ ht.ne',smul_add,smul_add,smul_smul,smul_smul] at w

end
end Thomson.G260
#print axioms Thomson.G260.fan_comb
