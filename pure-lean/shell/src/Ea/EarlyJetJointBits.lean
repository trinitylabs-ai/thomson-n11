import EarlyJetJoint
import EarlyJetBit
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
namespace Input
open Thomson.Radix.Panel
open Thomson.EarlyJet.Packed Finset
set_option maxHeartbeats 1200000

theorem tile_step (w n : Nat) : tile w (n+1) = 1 + 2^w*tile w n := by
  rw [tile,Nat.shiftLeft_eq,Nat.mul_comm]

theorem fits_step {w b n x : Nat} (hb : b < w) (h : fits w b (n+1) x = true) :
    x % 2^w < 2^(b+1) ∧ fits w b n (x/2^w) = true := by
  have ht : 2^(b+1)-1 < (2:ℕ)^w := by
    have hp : 0 < (2:ℕ)^(b+1) := by positivity
    have hle : (2:ℕ)^(b+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
    omega
  rw [fits,beq_iff_eq,tile_step,
      show (2^(b+1)-1)*(1+2^w * tile w n) = 2^(b+1)-1+2^w*((2^(b+1)-1)*tile w n) by ring] at h
  constructor
  · have e := congrArg (fun y : ℕ => y % 2^w) h
    simp only [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht] at e
    have hp : 0 < (2:ℕ)^(b+1) := by positivity
    have hle : x % 2^w ≤ 2^(b+1)-1 := by rw [← e]; exact Nat.and_le_right
    omega
  · have e := congrArg (fun y : ℕ => y / 2^w) h
    simp only [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (by positivity : 0 < 2^w),
      Nat.div_eq_of_lt ht,zero_add] at e
    exact beq_iff_eq.mpr e

theorem read_succ (w b x i : Nat) :
    read w b x (i+1) = read w b (x/2^w) i := by
  simp only [Thomson.Radix.Panel.read,Thomson.Radix.Panel.digit,Nat.shiftRight_eq_div_pow,mul_add,mul_one,pow_add,Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2^(w*i))]

theorem read_bound {w b n x : Nat} (hb : b < w) (h : fits w b n x = true)
    {i : ℕ} (hi : i < n) : |read w b x i| ≤ (2:ℤ)^b := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have ⟨hl,hr⟩ := fits_step hb h
    cases i with
    | zero =>
      rw [pow_succ] at hl
      simp only [Thomson.Radix.Panel.read,Thomson.Radix.Panel.digit,mul_zero,Nat.shiftRight_zero,abs_le]
      have hq : ((2^b:ℕ):ℤ) = (2:ℤ)^b := by push_cast; rfl
      rw [← hq]
      omega
    | succ i =>
      rw [read_succ]
      exact ih hr (by omega)

theorem centered_step (w b n x : ℕ) :
    centered w b (n+1) x =
    read w b x 0 + centered w b n (x/2^w) * ((2^w:ℕ):ℤ) := by
  have he := congrArg (fun k : ℕ => (k:ℤ)) (Nat.mod_add_div x (2^w))
  simp only [centered,Thomson.Radix.Panel.read,tile_step,Thomson.Radix.Panel.digit,mul_zero,Nat.shiftRight_zero]
  push_cast at he ⊢
  linarith only [he]

theorem centered_eq {w b n x : Nat} (hb : b < w) (h : fits w b n x = true) :
    centered w b n x = Thomson.EarlyJet.Packed.code ((2^w:ℕ):ℤ) (fun i : Fin n => read w b x i.val) := by
  induction n generalizing x with
  | zero =>
    simp [fits,tile] at h
    subst x; simp [centered,tile,Thomson.EarlyJet.Packed.code]
  | succ n ih =>
    rw [centered_step,ih (fits_step hb h).2,split_code]
    simp only [Fin.val_zero,Fin.val_succ,read_succ]


end Input
open Thomson.Radix.Panel (read fits centered)
open Input (read_bound)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400

def enc (w : ℕ) (a : Mat) : ℤ := code ((base w)^19) (fun i => code (base w) (a i))
abbrev Idx := Fin 361
def split : C × C ≃ Idx := finProdFinEquiv
def tag (a : Mat) (t : Idx) : ℤ := a (split.symm t).1 (split.symm t).2

theorem joined (p q : C) : (split (p,q)).val = q.val+19*p.val := rfl

theorem enc_as (w : ℕ) (a : Mat) : enc w a = code (base w) (tag a) := by
  unfold enc code
  rw [← Equiv.sum_comp split (fun i => tag a i * base w ^ i.val),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by
    rw [tag,Equiv.symm_apply_apply,joined,pow_add,mul_assoc,pow_mul]

theorem clamp {w t : ℕ} {a : Mat} {z : Word}
    (h : ∀ i j, |a i j| ≤ z.mass) (he : z.val = enc w a)
    (hb : bounded w 361 z t = true) (i j : C) : |a i j| ≤ (t:ℤ) := by
  rw [enc_as] at he
  have ht := signed (f:=tag a) (fun _ => h _ _) he hb (split (i,j))
  simpa only [tag,Equiv.symm_apply_apply] using ht

theorem horner_fn {n : ℕ} (b : ℤ) (f : Fin n → ℤ) :
    Packed.horner b (List.ofFn f) = code b f := by
  induction n with
  | zero => simp [Packed.horner,code]
  | succ n ih =>
    rw [List.ofFn_succ,Packed.horner,ih,split_code,mul_comm b]
theorem line_val (b : ℤ) (f : C → ℤ) :
    (line b f).val = code b f := horner_fn _ _

theorem line_mass (b : ℤ) (f : C → ℤ) (i : C) :
    |f i| ≤ (line b f).mass := by
  simp only [line,List.map_ofFn,Function.comp_def,List.sum_ofFn,Int.natCast_natAbs]
  exact single_le_sum (f:=fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem exp_val (w x : ℕ) : (expand w x).val = enc w (slot x) := by
  simp only [expand,horner_fn,enc]

theorem exp_mass {x : ℕ} (hx : fits lane bits 361 x = true) (w : ℕ) (i j : C) :
    |slot x i j| ≤ (expand w x).mass := by
  exact read_bound (by decide : bits < lane) hx (show 19*i.val+j.val < 361 by omega)

end Thomson.EarlyJet.Kro.Joint
