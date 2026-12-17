import SideCashInt48
import BatchPrismEnd
namespace Thomson.Prism.Route.Cash48
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def plane : Poly := [([],intercept)] ++
  sumP (fun j => amplify (slope j) (variableAt j)) (List.finRange 19)
def offer48 (b : Bars) (w : List Poly) :=
  amplify 441 (totalP all) ++
  (amplify (-linearFee) radial ++ amplify quartic (mul radial radial)) ++
  (amplify (-mainScale) (sqsum b.cubic ++ sqsum b.quadratic) ++
    amplify innerScale (mul radial (sqsum b.quadratic))) ++
  amplify (-copyScale) (mul plane (sqsum w))
def diff48 (b : Bars) (w : List Poly) := part (offer48 b w)

structure Good (b : Bars) (w : List Poly) : Prop where
  frames : Stable b
  short : degree (sqsum w) 4
  mass : size (sqsum w) ≤ 209 * 2^134

theorem planeEval {K : Type} [CommRing K] (x : Letter → K) :
    evl x plane = intercept + ∑ j, (slope j:K) * x j.succ := by
  simp only [plane,plus,finP_eval,scalar_ev,variable_eval]
  congr 1
  simp [evl,weigh,atWord]

theorem planeEvalZ (i : I) (s : Fin 4) :
    evl (alt s (stamp i)) plane = planeNum i s := by
  rw [planeEval,planeNum,List.finRange,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [stamp,Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,Fold.huge,alt,
    χ,scalar,bits,Fold.signed,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]

theorem planeDeg : degree plane 1 := by
  apply deg_plus
  · simp [degree]
  · exact deg_all fun j _ => deg_scale _ (deg_var j)
theorem planeMass : size plane ≤ 2^39 := by
  simp only [plane,size_plus,plus_size,amplify,size_shift,var_size,Nat.mul_one]
  decide +kernel

theorem shape {b : Bars} {w : List Poly} (h : Good b w) : okay (diff48 b w) := by
  have hc : degree (sqsum b.cubic) 6 := group.bound h.frames.1
  have hq : degree (sqsum b.quadratic) 4 := group.bound h.frames.2.1
  have hd : degree (totalP all) 6 := deg_all fun n _ => deg_all fun t _ => deg_offer (all n) t
  apply good_part
  exact deg_plus (deg_plus (deg_plus (deg_scale _ hd)
    (deg_plus (deg_scale _ (deg_weaken deg_radial (by decide)))
      (deg_scale _ (deg_weaken (deg_mul deg_radial deg_radial) (by decide)))))
    (deg_plus (deg_scale _ (deg_plus hc (deg_weaken hq (by decide))))
      (deg_scale _ (deg_mul deg_radial hq))))
    (deg_scale _ (deg_weaken (deg_mul planeDeg h.short) (by decide)))

theorem small48 {b : Bars} {w : List Poly} (h : Good b w) :
    2*size (diff48 b w) < 2^384 := by
  have u := (group.mass h.frames.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.1)
  have v := (group.mass h.frames.2.1).trans (Nat.mul_le_mul_right _ h.frames.2.2.2)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (size_part _))
  simp only [offer48,size_plus,amplify,size_shift,size_mul,mass,weight_radial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ charge_limit) (le_refl _))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add u v))
         (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul planeMass h.mass)))) room
end
end Thomson.Prism.Route.Cash48
#print axioms Thomson.Prism.Route.Cash48.shape
#print axioms Thomson.Prism.Route.Cash48.small48
#print axioms Thomson.Prism.Route.Cash48.planeEvalZ
