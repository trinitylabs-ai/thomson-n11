import EarlyJetUnits
import EarlyJetCubic

/-! Convert the signed integer prices to bounds on the actual contact cubics. -/
namespace Thomson.EarlyJet
open EarlyPair
noncomputable section
namespace Integral

set_option maxHeartbeats 550000

theorem scaled {e f d : Int} (hd : 0 < (d:ℝ)) (he : 0 < (e:ℝ)) (hf : 0 < (f:ℝ)) :
    let s := (e:ℝ)/d
    let t := (f:ℝ)/(d:ℝ)^2
    let h := 2*s^3*t^3
    cubA1 s t / h = (A e f d:ℝ) / Z e f ∧
    cubA2 s t / h = (B e f d:ℝ) / Z e f ∧
    cubA3 s t / h = (C e f d:ℝ) / Z e f := by
  dsimp only
  unfold cubA1 cubA2 cubA3 cubR0 cubR1 cubR2 cubR3 A B C Z
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem identifies (i j : Fin 11) :
    let e := E i j
    let f := F i j
    let b := contact (s1 i j) (s2 i j)
    b.b1 = (b1 e f D:ℝ) / Z e f ∧
    b.b2 = (b2 e f D:ℝ) / Z e f ∧
    b.b3 = (b3 e f D:ℝ) / Z e f := by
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
  dsimp only at h
  dsimp only [contact,Cubic.change]
  rw [he,hf,h.1,h.2.1,h.2.2]
  unfold b1 b2 b3
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring

theorem payment {z v m : Int} (hz : 0 < z) (hlo : -m * z ≤ 10*v) (hhi : 10*v ≤ m*z) :
    |(v:ℝ)/z| ≤ (m:ℝ)/10 := by
  have hp : (0:ℝ) < (z:ℝ) := by exact_mod_cast hz
  have h₁ : -(m:ℝ) * z ≤ 10*(v:ℝ) := by exact_mod_cast hlo
  have h₂ : 10*(v:ℝ) ≤ (m:ℝ)*z := by exact_mod_cast hhi
  rw [abs_le, ← neg_div, div_le_div_iff₀ (by norm_num) hp,
    div_le_div_iff₀ hp (by norm_num)]
  constructor <;> linarith

end Integral

theorem coefficients {i j : Fin 11} (hij : i < j) :
    let b := contact (s1 i j) (s2 i j)
    |b.b1| ≤ 13/10 ∧ |b.b2| ≤ 21/10 ∧ |b.b3| ≤ 24/10 := by
  have hc := Integral.identifies i j
  dsimp only at hc ⊢
  rw [hc.1,hc.2.1,hc.2.2]
  obtain ⟨hz,a,b,c,d,e,f⟩ := Integral.checked i j hij
  refine ⟨?_,?_,?_⟩
  · simpa using Integral.payment (m:=13) hz a b
  · simpa using Integral.payment (m:=21) hz c d
  · simpa using Integral.payment (m:=24) hz e f

def allPrices (n : ℕ) : ℝ := 13/10 + 21/10*2^n + 24/10*3^n

theorem prices {i j : Fin 11} (hij : i < j) (n : ℕ) :
    (contact (s1 i j) (s2 i j)).loss n ≤ allPrices n := by
  have h := coefficients hij
  exact add_le_add (add_le_add h.1 (mul_le_mul_of_nonneg_right h.2.1 (by positivity)))
    (mul_le_mul_of_nonneg_right h.2.2 (by positivity))

end
end Thomson.EarlyJet
