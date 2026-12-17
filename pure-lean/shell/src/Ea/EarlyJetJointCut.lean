import EarlyJetJointLift
import EarlyJetJointSound
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Packet Packed Finset
open Thomson.Radix.Panel (tile fits centered)
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500

theorem trimmed (w b n x : ℕ) :
    centered w b n (x % 2^(w*n)) =
      code ((2^w:ℕ):ℤ) (fun i : Fin n => Thomson.Radix.Panel.read w b x i.val) := by
  induction n generalizing x with
  | zero => simp [centered,tile,code]
  | succ n ih =>
    rw [split_code]
    have h : (fun j : Fin n => Thomson.Radix.Panel.read w b x j.succ.val) =
        (fun j : Fin n => Thomson.Radix.Panel.read w b (x/2^w) j.val) :=
      funext fun _ => Input.read_succ _ _ _ _
    rw [h,←ih]
    simp only [centered,Thomson.Radix.Panel.read,Thomson.Radix.Panel.digit,Fin.val_zero,
      mul_zero,Nat.shiftRight_zero,Input.tile_step]
    rw [Nat.mul_succ,add_comm (w*n) w,pow_add,Nat.mod_mul]
    push_cast
    ring

theorem part_eq (z a n : ℕ) :
    part z a n = code (src:ℤ)
      (fun i : Fin n => Thomson.Radix.Panel.read lane cb z (a+i.val)) := by
  rw [part,Nat.and_two_pow_sub_one_eq_mod,trimmed]
  simp only [src,Thomson.Radix.Panel.read,Thomson.Radix.Panel.digit,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,mul_add,pow_add]

theorem slice_eq (g : List ℕ) (p q : C) :
    slice4 g p q = enc 127 (fun r s => fetch g (atIdx p q) (atIdx r s)) := by
  rw [slice4,part_eq,enc_as]
  change code (base 127) _ = _
  apply congrArg (code (n:=361) (base 127))
  funext h
  obtain ⟨⟨r,s⟩,rfl⟩ := split.surjective h
  rw [tag,Equiv.symm_apply_apply,joined,add_comm s.val]
  rfl

theorem turn_eq (g : List ℕ) (p q : C) :
    turn g p q = enc 127 (fun r s => fetch g (atIdx p r) (atIdx q s)) := by
  rw [turn,pack2,horner_fn,enc]
  change code ((base 127)^19) _ = _
  apply congrArg (code (n:=19) ((base 127)^19))
  funext r
  rw [part_eq]
  change code (base 127) _ = _
  apply congrArg (code (n:=19) (base 127))
  funext s
  simp only [fetch,atIdx,Fin.val_zero,add_zero,add_assoc]

theorem enc_prod (a b : C → ℤ) :
    enc 127 (fun i j => a i*b j) = pack2 a * pack1 b := by
  rw [pack1,pack2,horner_fn,horner_fn]
  change _ = code ((base 127)^19) a * code (base 127) b
  unfold enc code
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem enc_plus (a b : Packed.Mat) :
    enc 127 (fun i j => a i j + b i j) = enc 127 a + enc 127 b := by
  simp only [enc,code,add_mul,sum_add_distrib]

theorem cost_eq (p q : C) :
    cost p q = enc 127 (fun r s => tax p q * dead r s +
      tax p r * dead q s + tax q r * dead p s +
      dead p q * tax r s + dead p r * tax q s + dead q r * tax p s) := by
  have ht : enc 127 (fun i j => tax p q * dead i j) =
      tax p q * pack2 (fun r => pack1 (dead r)) := by
    simp only [pack2,pack1,horner_fn]
    change _ = tax p q * code ((base 127)^19) (fun r => code (base 127) (dead r))
    simp only [enc,code,mul_assoc,←mul_sum]
  have hu : enc 127 (fun i j => dead p q * tax i j) =
      dead p q * pack2 (fun r => pack1 (tax r)) := by
    simp only [pack2,pack1,horner_fn]
    change _ = dead p q * code ((base 127)^19) (fun r => code (base 127) (tax r))
    simp only [enc,code,mul_assoc,←mul_sum]
  rw [enc_plus,enc_plus,enc_plus,enc_plus,enc_plus,ht,hu,enc_prod,enc_prod,enc_prod,enc_prod]
  rfl
end Thomson.EarlyJet.Kro.Joint.Bank
