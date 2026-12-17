import EarlyJetBin
import EarlyJetEncode
import EarlyJetTile

namespace Thomson.EarlyJet.Kro
open Finset Packed PackedShell
set_option maxHeartbeats 1200000

theorem head {w n : ℕ} {x : ℕ} (f : Fin (n+1) → ℤ)
    (h : ∀ i, 0 ≤ x + f i ∧ x + f i < base w) :
    ((tile (w+1) (n+1) x:ℤ)+code (base w) f).toNat =
      2^(w+1) * ((tile (w+1) n x:ℤ)+code (base w) (fun i => f (Fin.succ i))).toNat +
      (x + f 0).toNat := by
  have nonneg {m : ℕ} (g : Fin m → ℤ) (hg : ∀ i, 0 ≤ x+g i) :
      0 ≤ (tile (w+1) m x:ℤ) + code (base w) g := by
    induction m with
    | zero => simp [tile,code]
    | succ m ih =>
      rw [tiles (by omega),split_code, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      have hf := mul_nonneg (show 0 ≤ base w by unfold base; positivity)
        (ih (fun i => g i.succ) (fun _ => hg _))
      unfold base at *
      linarith only [hf,hg 0]
  have hv := nonneg f (fun i => (h i).1)
  have ht := nonneg (fun i => f (Fin.succ i)) (fun i => (h _).1)
  apply (Nat.cast_inj (R:=ℤ)).mp
  rw [Int.toNat_of_nonneg hv, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg ht,
    Int.toNat_of_nonneg (h 0).1,tiles (by omega),split_code]
  unfold base
  push_cast
  ring

theorem digit {w n : ℕ} {x : ℕ} (f : Fin n → ℤ)
    (h : ∀ i, 0 ≤ x + f i ∧ x + f i < base w) (i : Fin n) :
    (((tile (w+1) n x:ℤ)+code (base w) f).toNat).testBit ((w+1)*i.val+w) =
      (x + f i).toNat.testBit w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hs : (x + f 0).toNat < 2^(w+1) := by
      rw [Int.toNat_lt' (by positivity)]
      simpa only [base,Nat.cast_pow,Nat.cast_ofNat] using (h 0).2
    rw [head f h,Nat.testBit_two_pow_mul_add _ hs]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Fin.val_succ,Nat.mul_succ,if_neg (by omega),
        show (w+1)*j.val+(w+1)+w-(w+1) = (w+1)*j.val+w by omega]
      exact ih (fun l => f l.succ) (fun _ => h _) j

theorem unsigned {n w t : ℕ} {f : Fin n → ℤ}
    (h : ∀ i, |f i|+(t:ℤ) < 2^w)
    (hb : below w n (code (base w) f) t = true) (i : Fin n) :
    -(t:ℤ) ≤ f i := by
  have h₁ (j : Fin n) :
      0 ≤ ((2^w+t:ℕ):ℤ) + f j ∧ ((2^w+t:ℕ):ℤ)+f j < base w := by
    unfold base
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    have hh := h j
    have hp := abs_nonneg (f j)
    have hx := le_abs_self (f j)
    have hy := neg_le_abs (f j)
    omega
  unfold below at hb
  dsimp only at hb
  have hd := congrArg (fun z : ℕ => z.testBit ((w+1)*i.val+w)) (eq_of_beq hb)
  have hm := test i.isLt (by omega : w < w+1)
    (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (by omega : w < w+1))
  simp only [Nat.testBit_and,hm,Nat.testBit_two_pow_self,Bool.and_true,
    digit f h₁] at hd
  by_contra! hnot
  have hh : (((2^w+t:ℕ):ℤ)+f i).toNat < 2^w := by
    rw [Int.toNat_lt' (by positivity)]
    push_cast
    omega
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hh).symm.trans hd)

theorem signed {n w t : ℕ} {f : Fin n → ℤ} {z : Word}
    (h : ∀ i, |f i| ≤ z.mass) (he : z.val = code (base w) f)
    (hb : bounded w n z t = true) (i : Fin n) : |f i| ≤ (t:ℤ) := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨hf,hp⟩,hm⟩ := hb
  have h₁ (j : Fin n) : |f j|+(t:ℤ) < 2^w := by linarith only [hf,h j]
  have h₂ (j : Fin n) : |-f j|+(t:ℤ) < 2^w := by rw [abs_neg]; exact h₁ _
  rw [he] at hp hm
  refine abs_le.mpr ⟨unsigned h₁ hp i,?_⟩
  have h₃ := unsigned (f:=fun j => -f j) h₂ (by
    simpa only [code,neg_mul,sum_neg_distrib] using hm) i
  simpa using h₃

end Thomson.EarlyJet.Kro
