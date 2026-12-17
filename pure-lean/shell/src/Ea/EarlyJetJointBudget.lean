import EarlyJetJointScalar
import EarlyJetJointGlobal
import EarlyJetVerified
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 6400

theorem sheet (p : C) : Licensed p (m3 p) := by
  fin_cases p
  · exact Packed.q0
  · exact Packed.q1
  · exact Packed.q2
  · exact Packed.q3
  · exact Packed.q4
  · exact Packed.q5
  · exact Packed.q6
  · exact Packed.q7
  · exact Packed.q8
  · exact Packed.q9
  · exact Packed.q10
  · exact Packed.q11
  · exact Packed.q12
  · exact Packed.q13
  · exact Packed.q14
  · exact Packed.q15
  · exact Packed.q16
  · exact Packed.q17
  · exact Packed.q18

theorem quad_coefficient (p q : C) : ink g2data p q = Q2 p q := by
  have he : Packed.entry g2data = Q2 := Packed.quadEq reg
  exact congrFun (congrFun he p) q

theorem cubic_coefficient (p q r : C) : ink (m3 p) q r = Q3 p q r := by
  have h := sheet p
  have he : Packed.entry (m3 p) = Q3 p := Packed.cubEq reg p _ h.1 h.2.1
  exact congrFun (congrFun he q) r

theorem floor_bound (a b : ℤ) (hb : 0 < b) : |(a:ℝ) / b - ((a / b : ℤ):ℝ)| ≤ 1 := by
  have h : (b:ℝ) > 0 := by exact_mod_cast hb
  have ha : (a:ℝ) = ((a%b:ℤ):ℝ) + (b:ℝ)*((a/b:ℤ):ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv a b).symm
  have hm : ((a%b:ℤ):ℝ) ≥ 0 := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have hp : ((a%b:ℤ):ℝ) ≤ b := by exact_mod_cast (Int.emod_lt_of_pos a hb).le
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [ha,hm,hp,h]

theorem loss2 (p q : C) :
    |(R:ℝ)^2 * (R2 p q / 2) - (pol2 p q:ℝ)| ≤ 1 := by
  rw [pol2,quad_coefficient]
  have h := floor_bound (Q2 p q * R^2) (4*scale^4) (by decide +kernel)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  convert h using 3
  rw [R2]
  have := sPos
  field_simp
  <;> ring

theorem loss3 (p q r : C) :
    |(R:ℝ)^2 * (Collar.H * R3 p q r) - (pol3 p q r:ℝ)| ≤ 1 := by
  rw [pol3,cubic_coefficient]
  have h := floor_bound (Q3 p q r * R^2 * 2200001) (60000000*scale^5) (by decide +kernel)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  convert h using 3
  rw [R3,Collar.H]
  have := sPos
  field_simp
  <;> ring

theorem square_offset : (R:ℝ)^2 * (2/10^4) = (funds:ℝ) := by norm_num [R,funds]

theorem loss_tax (p q : C) :
    |(R:ℝ)^2 * (R2 p q / 2 - (2/10^4)*(dead p q:ℝ)) - (tax p q:ℝ)| ≤ 1 := by
  rw [tax,Int.cast_sub,Int.cast_mul,mul_sub,←mul_assoc _ (2/10^4),square_offset,sub_sub_sub_cancel_right]
  exact loss2 p q

end
end Thomson.EarlyJet.Kro.Joint.Bank
