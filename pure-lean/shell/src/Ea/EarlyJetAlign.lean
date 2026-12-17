import EarlyJetPrices
import EarlyJetFour
import EarlyJetPrizes

namespace Thomson.EarlyJet.Packet
open Integral EarlyPair Four
noncomputable section
set_option maxHeartbeats 900000

theorem den_pos (i : S) : (0:ℝ) < den i := by exact_mod_cast (Packed.denom.1 i).1
theorem dd_pos (i j : S) : (0:ℝ) < dd i j := by
  rw [dd,Int.cast_mul]
  exact mul_pos (den_pos i) (den_pos j)
theorem zz_pos {i j : S} (hij : i < j) : (0:ℝ) < zz i j := by
  unfold zz
  push_cast
  exact mul_pos (by exact_mod_cast (checked i j hij).1) (pow_pos (dd_pos _ _) _)

theorem scale0 {e f d : Int} (hd : 0 < (d:ℝ)) (he : 0 < (e:ℝ)) (hf : 0 < (f:ℝ)) :
    let s := (e:ℝ)/d
    let t := (f:ℝ)/(d:ℝ)^2
    let h := 2*s^3*t^3
    cubA0 s t / h = (((3 * e^4 * f^2 - 3 * e^2 * f^3 - f^4)*d : ℤ):ℝ) / Z e f := by
  dsimp only
  unfold cubA0 cubR0 cubR1 Z
  push_cast
  field_simp
  ring

theorem identify0 (i j : S) :
    (contact (s1 i j) (s2 i j)).b0 = (a0 i j:ℝ) / Z (E i j) (F i j) := by
  have hp := (all_contacts.2.2 i j).1
  have hq := (all_contacts.2.2 i j).2.1
  have dpos : (0:ℝ) < ((D:Int):ℝ) := by exact_mod_cast all_contacts.2.1
  have epos : (0:ℝ) < (E i j:ℝ) := by unfold E; push_cast; positivity
  have fpos : (0:ℝ) < (F i j:ℝ) := by unfold F; push_cast; positivity
  have he : s1 i j + s2 i j = (E i j:ℝ) / ((D:Int):ℝ) := by
    unfold s1 s2 E
    push_cast
    rw [add_div]
  have hf : s1 i j * s2 i j = (F i j:ℝ) / ((D:Int):ℝ)^2 := by
    unfold s1 s2 F
    push_cast
    rw [sq, div_mul_div_comm]
  have h := scaled dpos epos fpos
  have h0 := scale0 dpos epos fpos
  dsimp only at h h0
  dsimp only [contact,Cubic.change]
  rw [he,hf,h0,h.1,h.2.1,h.2.2]
  unfold a0 b0
  push_cast
  ring

theorem align {i j : S} (hij : i < j) :
    let b := derivatives (contact (s1 i j) (s2 i j)) ((cc i j:ℝ)/dd i j)
    b.v = (k0 i j:ℝ) / zz i j ∧ b.b1 = (k1 i j:ℝ) / zz i j ∧
      b.b2 = (k2 i j:ℝ) / zz i j ∧ b.b3 = (k3 i j:ℝ) / zz i j := by
  have hd := dd_pos i j
  have hz : (0:ℝ) < Z (E i j) (F i j) := by exact_mod_cast (checked i j hij).1
  have hs := identifies i j
  dsimp only at hs
  dsimp only [derivatives,Cubic.ev]
  rw [identify0,hs.1,hs.2.1,hs.2.2]
  unfold k0 k1 k2 k3 zz a1 a2 a3
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

theorem floorVal {z d : ℤ} (hd : (0:ℝ) < d) :
    ((z/d : ℤ):ℝ) ≤ (z:ℝ)/d := by
  rw [le_div_iff₀ hd]
  exact_mod_cast Int.ediv_mul_le z (by exact_mod_cast hd.ne' : d ≠ 0)

theorem ceilVal {z d : ℤ} (hd : (0:ℝ) < d) : (z:ℝ)/d ≤ ce z d := by
  have h := floorVal (z := -z) hd
  rw [Int.cast_neg,neg_div] at h
  rw [ce,Int.cast_neg]
  linarith only [h]

end
end Thomson.EarlyJet.Packet
