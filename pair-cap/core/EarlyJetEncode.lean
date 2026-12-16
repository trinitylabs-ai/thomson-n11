import EarlyJetCompact
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Signed Kronecker substitution on coefficient planes. Carries cannot
hide an error since twice the absolute value of each digit is < radix. -/
namespace Thomson.EarlyJet.Packed
open Packet Finset
set_option maxHeartbeats 800000

def code {n : ℕ} (b : ℤ) (f : Fin n → ℤ) : ℤ :=
  ∑ i, f i * b^i.val

theorem split_code {n : ℕ} (b : ℤ) (f : Fin (n+1) → ℤ) :
    code b f = f 0 + code b (fun i : Fin n => f i.succ) * b := by
  unfold code
  rw [Fin.sum_univ_succ, sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

theorem code_size {b : ℤ} (hb : 0 < b) {n : ℕ} (f : Fin n → ℤ)
    (h : ∀ i, 2 * |f i| < b) :
    2 * |code b f| < b^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [split_code,pow_succ]
    have hu := ih (fun i : Fin n => f i.succ) (fun i => h _)
    have hh := h 0
    have hx := abs_add_le (f 0) (code b (fun i : Fin n => f i.succ) * b)
    rw [abs_mul,abs_of_pos hb] at hx
    have hr := mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt hu) hb.le
    linarith

theorem code_injective {b : ℤ} (hb : 0 < b) {n : ℕ} (f g : Fin n → ℤ)
    (hf : ∀ i, 2 * |f i| < b) (hg : ∀ i, 2 * |g i| < b)
    (he : code b f = code b g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [split_code,split_code] at he
    have hd : b ∣ f 0 - g 0 := by
      refine ⟨code b (fun i : Fin n => g i.succ) - code b (fun i : Fin n => f i.succ),?_⟩
      linarith only [he]
    have hs : |f 0 - g 0| < b := by
      have q := abs_sub_le (f 0) 0 (g 0)
      simp only [sub_zero, zero_sub, abs_neg] at q
      linarith only [hf 0,hg 0,q]
    have hn : (f 0 - g 0).natAbs < b.natAbs := by
      rw [← Int.natCast_natAbs] at hs
      omega
    have h0 := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn)
    rw [h0] at he
    have hh := ih (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)
      (fun i => hf _) (fun i => hg _) (mul_right_cancel₀ hb.ne' (add_left_cancel he))
    funext i
    refine Fin.cases h0 (fun k => congrFun hh k) i

theorem horner_sum (b : ℤ) (l : List ℤ) {n : ℕ} (hl : l.length = n) :
    horner b l = code b (fun i : Fin n => l.getD i.val 0) := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp hl
    simp [this,horner,code]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons h t =>
      have hlen : t.length = n := by simpa using hl
      rw [horner, split_code, ih _ hlen, mul_comm b]
      rfl

abbrev Mat := C → C → ℤ
def encode (M : Mat) := code rowBase (fun i => code radix (M i))
def entry (l : List (List ℤ)) (p q : C) := (l.getD p.val []).getD q.val 0

theorem injective (f g : Mat)
    (hf : ∀ i j, 2 * |f i j| < radix) (hg : ∀ i j, 2 * |g i j| < radix)
    (he : encode f = encode g) : f = g := by
  have hpos : 0 < radix := by decide +kernel
  have hrow : 0 < rowBase := by unfold rowBase; positivity
  have h := code_injective hrow _ _ (fun i => code_size hpos (f i) (hf i))
    (fun i => code_size hpos (g i) (hg i)) he
  exact funext fun i => code_injective hpos _ _ (hf i) (hg i) (congrFun h i)

theorem listed {l : List (List ℤ)} (hl : valid l = true) (p : C) :
    small (10^108) (l.getD p.val []) = true := by
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp hl
  have hn' : l.length = 19 := eq_of_beq hn
  have hp : p.val < l.length := by rw [hn']; exact p.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact List.all_eq_true.mp hs _ (List.getElem_mem hp)

theorem small_entry {l : List ℤ} {k : ℤ} (hl : small k l = true) (p : C) :
    |l.getD p.val 0| ≤ k := by
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp hl
  have hn' : l.length = 19 := eq_of_beq hn
  have hp : p.val < l.length := by rw [hn']; exact p.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact abs_le.mpr (of_decide_eq_true (List.all_eq_true.mp hs _ (List.getElem_mem hp)))

theorem flat_sound {l : List (List ℤ)} (hl : valid l = true) :
    flat l = encode (entry l) := by
  have h : l.length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp hl).1
  unfold flat encode
  rw [horner_sum rowBase _ (show (l.map (horner radix)).length = 19 by simp [h])]
  apply congrArg (code rowBase)
  funext p
  have hp : p.val < l.length := by rw [h]; exact p.isLt
  have hm : (l.getD p.val []).length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp (listed hl p)).1
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hp]
  unfold entry
  rw [← horner_sum radix _ hm]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp]
  rfl

theorem recover {l : List (List ℤ)} (hl : valid l = true) {M : Mat}
    (hM : ∀ i j, |M i j| ≤ 10^108) (he : flat l = encode M) :
    entry l = M := by
  rw [flat_sound hl] at he
  have h : ∀ z : ℤ, |z| ≤ 10^108 → 2 * |z| < radix := by
    intro z hz
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (by norm_num)) (by decide +kernel)
  exact injective _ _ (fun i j => h _ (small_entry (listed hl i) j))
    (fun i j => h _ (hM i j)) he

end Thomson.EarlyJet.Packed
