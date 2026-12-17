import SideCashInt69
import BatchPrismEnd
import PrismSeal
import SideMidMove

namespace Thomson.Prism.Route.Cash69
open Finset Thomson.EarlyJet.Price74 Thomson.Frame33
noncomputable section
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-- Keep the cap stencil factored. No list of degree-six monomials is evaluated. -/
def points (j : Fin 4) := linear (all 37) j
def tilt := sumP (fun j => amplify (lam j) (variableAt j)) (List.finRange 19)
def cutP : Poly :=
  [([],1550118*gauge^2)] ++
  (amplify ((-11629023)*8*gauge) (points 0) ++
   amplify (1209381*8*gauge) (points 1) ++
   amplify ((-4498416)*8*gauge) (points 2) ++
   amplify (1209381*8*gauge) (points 3)) ++
  amplify (7458341*64) (pw (points 0) 2 ++ pw (points 1) 2) ++
  amplify (8633467*64) (pw (points 2) 2 ++ pw (points 3) 2)
def shot := mul cutP (pw tilt 4)
theorem pointDeg (j : Fin 4) : degree (points j) 1 := deg_linear _ _
theorem tiltDeg : degree tilt 1 := deg_all fun j _ => deg_scale _ (deg_var j)
theorem cutDeg : degree cutP 2 := by
  have lo (j) := deg_weaken (pointDeg j) (by decide : 1 ≤ 2)
  have hi (j) := deg_pw (pointDeg j) 2
  have cons : degree [([],1550118*gauge^2)] 2 := by simp [degree]
  exact deg_plus (deg_plus (deg_plus cons
    (deg_plus (deg_plus (deg_plus (deg_scale _ (lo 0)) (deg_scale _ (lo 1)))
    (deg_scale _ (lo 2))) (deg_scale _ (lo 3))))
    (deg_scale _ (deg_plus (hi 0) (hi 1)))) (deg_scale _ (deg_plus (hi 2) (hi 3)))
theorem shotDeg : degree shot 6 := deg_mul cutDeg (deg_pw tiltDeg 4)
theorem tiltSize : size tilt ≤ 2^49 := by
  simp only [tilt,plus_size,amplify,size_shift,var_size,Nat.mul_one]
  exact rows.2
theorem cutSize : size cutP ≤ 2^126 := by
  simp only [cutP,size_plus,amplify,size_shift,size_pw,points,lin_size]
  decide +kernel
theorem shotSize : size shot ≤ 2^126 * (2^49)^4 := by
  rw [shot,size_mul,size_pw]
  exact Nat.mul_le_mul cutSize (Nat.pow_le_pow_left tiltSize 4)

theorem rowEval (i : I) (s : Fin 4) (v : Fin 19 → ℤ) :
    (∑ j, v j * alt s (stamp i) j.succ) = rowAt v i s := by
  rw [rowAt,List.finRange,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  simp only [stamp,Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,Fold.huge,alt,
    χ,scalar,bits,Fold.signed,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]

theorem constEval {K : Type} [CommRing K] (x : Letter → K) (k : ℤ) :
    evl x [([],k)] = (k:K) := by simp [evl,weigh,atWord]
theorem stampShot (i : I) (s : Fin 4) : evl (alt s (stamp i)) shot = billAt i s := by
  have eq (j) : evl (alt s (stamp i)) (points j) = rowAt ((all 37).coeff j) i s := by
    rw [points,linear_eval]
    simp only [Int.cast_id]
    exact rowEval _ _ _
  have et : evl (alt s (stamp i)) tilt = rowAt lam i s := by
    simp only [tilt,finP_eval,scalar_ev,variable_eval,Int.cast_id]
    exact rowEval _ _ _
  simp only [shot,times_ev,powers,et,cutP,plus,scalar_ev,eq,constEval,Int.cast_id,
    billAt,quadAt]

theorem realCut (u : Dir) :
    evl (pluck u) cutP =
      (gauge:ℝ)^2 * SideMid.quad (fun j => (8/25:ℝ)*(all 37).y u j) := by
  simp only [cutP,plus,scalar_ev,points,powers,linear_real,constEval,SideMid.quad,gauge]
  push_cast
  ring

theorem shotOK (u : Dir)
    (h : 0 ≤ SideMid.quad (fun j => (8/25:ℝ)*(all 37).y u j)) :
    0 ≤ evl (pluck u) shot := by
  rw [shot,times_ev,powers,realCut]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) h) (by positivity)
end
end Thomson.Prism.Route.Cash69
#print axioms Thomson.Prism.Route.Cash69.shotDeg
#print axioms Thomson.Prism.Route.Cash69.shotSize
#print axioms Thomson.Prism.Route.Cash69.stampShot
#print axioms Thomson.Prism.Route.Cash69.shotOK
