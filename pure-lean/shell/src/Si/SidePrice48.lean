import SideTest48
import SideHalf42
import SideHalf48

namespace Thomson.Prism.Route.Cash48
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

theorem realPlane (u : Dir) :
    evl (pluck u) plane = linearDen * Parity.SideHalf.side48 u := by
  rw [planeEval,Parity.SideHalf.side48,Literal.SideCopy.lin,mul_sub,← mul_assoc,mul_sum]
  simp only [pluckS]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · norm_num [intercept,linearDen]
  · apply sum_congr rfl
    intro j _
    simp only [slope,Parity.SideHalf.price,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    norm_num [linearDen]
    ring

def debit48 (q : ℝ) := (139/10^6:ℝ)*((1/(21/50:ℝ)^2 + 1/(12/25:ℝ)^2)*q -
  (8/25:ℝ)^2/((21/50:ℝ)^2*(12/25:ℝ)^2)*q^2)

theorem dominates {r : ℝ} (hr : 21/50 ≤ r) (ht : r ≤ 12/25) :
    (139/10^6:ℝ) ≤ (8/25:ℝ)^2 * debit48 ((r/(8/25))^2) := by
  have hp := mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21/50) hr 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 21/50).trans hr) ht 2))
  have hm : (8/25:ℝ)^2 * debit48 ((r/(8/25))^2) - 139/10^6 =
      (139/10^6:ℝ)*((r^2-(21/50)^2)*((12/25)^2-r^2))/((21/50)^2*(12/25)^2) := by
    unfold debit48
    ring
  rw [← sub_nonneg,hm]
  exact div_nonneg (mul_nonneg (by norm_num) hp) (by norm_num)

theorem reserve {q : ℝ} (hq : 1 ≤ q) :
    (toll48:ℝ) < 441*C * (q/2^15) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hq (show (0:ℝ) ≤ 2^15 by norm_num))
    (mul_nonneg (by norm_num) cp.le))
  rw [show toll48 = 13443471393420882158819354713484870663457796262122255406257398864463801616115075414728449720320 by decide +kernel]
  norm_num [C,B]

theorem debitIdentity (q e : ℝ) :
    441*(C*e)+((-linearFee:ℝ)*q+quartic*(q*q)) ≤
      441*C*(e-debit48 q-q/2^15) := by
  have hm : (quartic:ℝ) ≤ 139 * C / 900 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 900)).mpr
    exact_mod_cast (show quartic * 900 ≤ 139 * C by decide +kernel)
  refine (add_le_add (le_refl _) (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right hm (mul_self_nonneg q)))).trans_eq ?_
  norm_num [C,B,linearFee,debit48]
  ring

theorem prices {x : Letter → ℝ} (b : Bars) (w : List Poly)
    (hq : evl x radial ≤ 441/196) (hl : 0 ≤ evl x plane) :
    evl x (offer48 b w) ≤ 441*evl x (totalP all) +
    ((-linearFee:ℝ)*evl x radial + quartic*(evl x radial * evl x radial)) := by
  have hp : (0:ℝ) ≤ copyScale := by exact_mod_cast positive.1.le
  have hm : (0:ℝ) ≤ mainScale := by exact_mod_cast positive.2.1.le
  have hi : (innerScale:ℝ) * 441 = 196 * mainScale := by exact_mod_cast positive.2.2.2
  have hc := mul_nonneg hp (mul_nonneg hl (s_value x w))
  have hn := mul_nonneg hm (s_value x b.cubic)
  have hh : 0 ≤ (mainScale:ℝ) - innerScale * evl x radial := by
    have hd : (innerScale:ℝ) = 196 * mainScale / 441 := by linarith only [hi]
    rw [hd]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hq
      (div_nonneg (mul_nonneg (by norm_num) hm) (by norm_num))).trans_eq (by ring))
  have hb := mul_nonneg hh (s_value x b.quadratic)
  simp only [offer48,plus,scalar_ev,times_ev,Int.cast_neg,Int.cast_ofNat]
  linarith only [hn,hb,hc]

theorem taken (b : Bars) (w : List Poly) (u : Dir)
    (hq : evl (pluck u) radial ≤ 441/196) (hl : 0 ≤ Parity.SideHalf.side48 u) :
    evl (pluck u) (offer48 b w) ≤ 441*C*
      (Blossom.normalized (c all u) (8/25) -
       debit48 (evl (pluck u) radial) - (evl (pluck u) radial)/2^15) := by
  have p : 0 ≤ evl (pluck u) plane := by
    rw [realPlane]
    exact mul_nonneg (by norm_num [linearDen]) hl
  refine le_trans (prices b w hq p) ?_
  rw [total_real]
  exact debitIdentity _ _
end
end Thomson.Prism.Route.Cash48
#print axioms Thomson.Prism.Route.Cash48.taken
#print axioms Thomson.Prism.Route.Cash48.reserve
#print axioms Thomson.Prism.Route.Cash48.dominates
