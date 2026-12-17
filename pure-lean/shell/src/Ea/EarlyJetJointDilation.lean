import EarlyJetJointExpand
import EarlyJetJointBits
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packed
open Thomson.Radix.Panel (tile)
set_option maxHeartbeats 950000

theorem shrink {n k x : ℕ} (hx : x < 2^k) (h : ℕ) :
    (x * tile k (n+h)) / 2^(k*n) = x * tile k h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,Input.tile_step,Nat.mul_succ,Nat.add_comm (k*n),pow_add,
      ←Nat.div_div_eq_div_mul,Nat.mul_add x,mul_one,Nat.mul_left_comm x (2^k),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,ih]

theorem gather {w k h i : ℕ} (v : ℕ) (hi : i < h) (hw : w*h ≤ k) :
    (((v % 2^(w*h))*tile k h) / 2^((k+w)*i)) % 2^w =
      (v / 2^(w*i)) % 2^w := by
  let x := v % 2^(w*h)
  have hx : x < 2^k := (Nat.mod_lt _ (by positivity : 0 < 2^(w*h))).trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  have he : ((v % 2^(w*h))*tile k h) / 2^(k*i) = x * tile k (h-i) := by
    simpa only [Nat.add_sub_cancel' hi.le] using (shrink (n:=i) hx (h-i))
  rw [add_mul,pow_add,←Nat.div_div_eq_div_mul,he,←Nat.mod_mul_right_div_self,
    ←Nat.mod_mul_right_div_self,←pow_add]
  have h1 : 2^(w*i+w) ∣ (2:ℕ)^(w*h) :=
    pow_dvd_pow _ (by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ hi)
  have h2 := Nat.dvd_trans h1 (pow_dvd_pow 2 hw)
  have hd : (x*tile k (h-i)) % (2^(w*i+w)) = v % (2^(w*i+w)) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show h-i ≠ 0 by omega)
    rw [hn,Input.tile_step,←Nat.mod_mod_of_dvd _ h2,mul_add,mul_one,
      Nat.mul_left_comm x (2^k),Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ h2]
    exact Nat.mod_mod_of_dvd _ h1
  rw [hd]

def strip (w B n x : ℕ) :=
  (((x &&& ((2^w-1)*tile B n)):ℕ):ℤ) - (2^bits*tile B n:ℕ)

theorem strip_succ {w B : ℕ} (hw : w ≤ B) (n x : ℕ) :
    strip w B (n+1) x = ((x%2^w:ℕ):ℤ) - (2^bits:ℕ) +
      ((2^B:ℕ):ℤ)*strip w B n (x/2^B) := by
  let t := 2^w-1
  have ht : t < 2^B := Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
    (Nat.pow_le_pow_right (by decide) hw)
  have h₁ : (x &&& (t*tile B (n+1))) % 2^B = x % 2^w := by
    rw [Nat.and_mod_two_pow,Input.tile_step,mul_add,mul_one,Nat.mul_left_comm t (2^B),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hw))
  have h₂ : (x &&& (t*tile B (n+1))) / 2^B = x/2^B &&& (t*tile B n) := by
    rw [Nat.and_div_two_pow,Input.tile_step,mul_add,mul_one,Nat.mul_left_comm t (2^B),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ht,zero_add]
  have hm := Nat.mod_add_div (x &&& (t*tile B (n+1))) (2^B)
  rw [h₁,h₂] at hm
  unfold strip
  rw [←hm,Input.tile_step]
  push_cast
  ring

theorem strip_eq {w B : ℕ} (hw : w ≤ B) (n x : ℕ) :
    strip w B n x = code ((2^B:ℕ):ℤ)
      (fun i : Fin n => (((x/2^(B*i.val) % 2^w):ℕ):ℤ) - (2^bits:ℕ)) := by
  induction n generalizing x with
  | zero => simp [strip,code,tile]
  | succ n ih =>
    rw [strip_succ hw,ih,split_code,mul_comm ((2^B:ℕ):ℤ)]
    simp only [Fin.val_zero,mul_zero,pow_zero,Nat.div_one,Fin.val_succ,Nat.mul_succ,
      Nat.add_comm (B*_ ) B,pow_add,Nat.div_div_eq_div_mul]

end Thomson.EarlyJet.Kro.Joint.Bank
