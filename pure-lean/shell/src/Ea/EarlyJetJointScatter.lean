import EarlyJetJointDilation
import EarlyJetJointStrip
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packed
open Thomson.Radix.Panel (tile)
set_option maxHeartbeats 1100000

theorem stripe_eq {h : ℕ} (hh : h ≤ 379) (v : ℕ) :
    stripe lane h v = code (pitch:ℤ) (fun i : Fin h =>
      (((v/2^(lane*i.val) % 2^lane):ℕ):ℤ) - (2^bits:ℕ)) := by
  have he : pitch = 2^(lane * 380) := by rw [pitch,src,pow_mul]
  change strip lane (lane*380) h ((v &&& (2^(lane*h)-1))*tile (lane*379) h) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,strip_eq (by decide : lane ≤ lane*380),he]
  apply congrArg (code (n:=h) _)
  funext i
  rw [show lane*380=lane*379+lane by decide,gather (w:=lane) (k:=lane*379) v i.isLt (Nat.mul_le_mul_left _ hh)]

theorem reads (i h x : ℕ) (hh : h ≤ 379) :
    stripe lane h (x >>> (lane*i)) =
      code (pitch:ℤ) (fun j : Fin h => Thomson.Radix.Panel.read lane bits x (i+j.val)) := by
  rw [stripe_eq hh]
  simp only [Thomson.Radix.Panel.read, Thomson.Radix.Panel.digit,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,Nat.mul_add,pow_add]

theorem same (i : ℕ) (hi : i = 0 ∨ 19 ≤ i) (x : Col) :
    dilate i 19 x = contribution i 19 x := by
  rw [dilate,contribution,horner_eq]
  rcases hi with rfl|hi
  · rw [if_pos (by decide : (0:ℕ)<19),reads _ _ _ (by decide)]
    have he (j : Fin 19) : lookup x (0+j.val) =
        Thomson.Radix.Panel.read lane bits x.2.1 (0+j.val) := by
      rw [lookup,if_pos (by omega)]
    simp only [he]
  · rw [if_neg (not_lt.mpr hi),reads _ _ _ (by decide)]
    have he (j : Fin 19) : lookup x (i+j.val) =
        Thomson.Radix.Panel.read lane bits x.2.2 (i-19+j.val) := by
      rw [lookup,if_neg (by omega),show i+j.val-19=i-19+j.val by omega]
    simp only [he]

theorem of_quick {l : List Col} {i : ℕ} {g : List ℕ} (h : quick l i g) : checked l i g := by
  obtain ⟨hlen,hu,hi,hf,he⟩ := h
  refine ⟨by omega,hf,?_⟩
  rw [result,hlen,←he,show contribution i 19 = dilate i 19 by
    exact (funext (same i hi)).symm]

end Thomson.EarlyJet.Kro.Joint.Bank
