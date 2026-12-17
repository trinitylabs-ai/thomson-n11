import ShellPhysicalKLPackProof

/-! The signs and the rounded midpoint transform of a packed word.
The proof does not assume that the top of a word has any special form. -/
namespace Thomson.PackedShell
open Finset
set_option maxHeartbeats 1800000

theorem foldPlus_eq (f : ℕ → ℕ) (k : ℕ) : foldPlus f k = ∑ j ∈ range k, f j := by
  induction k with
  | zero => simp [foldPlus]
  | succ k ih => rw [foldPlus,ih,sum_range_succ]

theorem foldAnd_ok {f : ℕ → Bool} {k : ℕ} (h : foldAnd f k = true) (j : ℕ) (hj : j < k) :
    f j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [foldAnd,Bool.and_eq_true] at h
    rcases (show j ≤ k by omega).eq_or_lt with rfl|lt
    · exact h.2
    · exact ih h.1 lt

theorem bit_price {m n k d : ℕ} {a : Bank} (hk : k < m) (h : signTest m n k d a = true)
    {i l : ℕ} (hi : i < d) (hl : l < n) : 2^k ≤ slot m (a i) l := by
  unfold signTest at h
  have hs : (a i &&& tile m n (2^k)) = tile m n (2^k) := eq_of_beq (foldAnd_ok h _ hi)
  have hv := congrArg (fun x : ℕ => x.testBit (m*l+k)) hs
  have ht : 2^k < (2:ℕ)^m := Nat.pow_lt_pow_right (by decide) hk
  simp only [Nat.testBit_and,tile_at hl hk ht,Nat.testBit_two_pow_self,Bool.and_true] at hv
  by_contra! hlt
  have hlb := Nat.testBit_lt_two_pow hlt
  rw [slot_bits,decide_eq_true hk,Bool.true_and,hv] at hlb
  contradiction

theorem suffix {m n k b : ℕ} (hk : k+b ≤ m) (z : ℕ) {l : ℕ} (hl : l < n) :
    slot m ((z >>> k) &&& tile m n (2^b-1)) l =
      (slot m z l / 2^k) % 2^b := by
  have hx : 2^b-1 < (2:ℕ)^m := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
    (Nat.pow_le_pow_right (by norm_num) (show b ≤ m by omega))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [slot_bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,slot_bits]
  by_cases h : i < m
  · rw [Nat.testBit_and,Nat.testBit_shiftRight,tile_at hl h hx,Nat.testBit_two_pow_sub_one]
    by_cases hb : i < b
    · rw [show k+(m*l+i) = m*l+(i+k) by omega]
      simp [h,hb,show i+k < m by omega]
    · simp [hb]
  · simp [h,show ¬i < b by omega]

def low (m x k : ℕ) := x % 2^(m*k)
theorem low_step (m x k : ℕ) :
    low m x (k+1) = low m x k + 2^(m*k)*slot m x k := by
  rw [low,Nat.mul_succ,pow_add,Nat.mod_mul,slot,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rfl

theorem low_lt (m x k : ℕ) : low m x k < 2^(m*k) := Nat.mod_lt _ (by positivity)

theorem low_sum {m n : ℕ} {s : Finset ℕ} (a w : Bank)
    (h : ∀ k < n, (∑ j ∈ s, w j*slot m (a j) k) < 2^m) :
    low m (∑ j ∈ s, w j*a j) n = ∑ j ∈ s, w j*low m (a j) n := by
  induction n with
  | zero => simp [low,Nat.mod_one]
  | succ n ih =>
    have hb : (∑ j ∈ s, w j*low m (a j) (n+1)) < 2^(m*(n+1)) := by
      simp only [low_step,Nat.mul_add,sum_add_distrib,
        mul_left_comm (w _) (2^(m*n)),← Finset.mul_sum,
        ← ih (fun k hk => h k (by omega)),Nat.mul_succ,pow_add]
      have hh := Nat.mul_le_mul_left (2^(m*n)) (h n (by omega))
      rw [Nat.mul_succ] at hh
      exact lt_of_lt_of_le (Nat.add_lt_add_right (low_lt _ _ _) _) (by omega)
    have hm := Nat.ModEq.sum (s:=s) (fun j _ =>
      (Nat.mod_modEq (a j) (2^(m*(n+1)))).symm.mul_left (w j))
    unfold Nat.ModEq at hm
    change low m (∑ j ∈ s, w j*a j) (n+1) =
      (∑ j ∈ s, w j*low m (a j) (n+1)) % 2^(m*(n+1)) at hm
    exact hm.trans (Nat.mod_eq_of_lt hb)

theorem slot_sum {m n : ℕ} {s : Finset ℕ} (a w : Bank)
    (h : ∀ k < n, (∑ j ∈ s, w j*slot m (a j) k) < 2^m) {k : ℕ} (hk : k < n) :
    slot m (∑ j ∈ s, w j*a j) k = ∑ j ∈ s, w j*slot m (a j) k := by
  have t := low_sum (m:=m) (n:=k+1) (s:=s) a w (fun j hj => h j (by omega))
  simp only [low_step,Nat.mul_add,sum_add_distrib,
    mul_left_comm (w _) (2^(m*k)),← Finset.mul_sum,
    low_sum (m:=m) (n:=k) (s:=s) a w (fun j hj => h j (by omega))] at t
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel t)

theorem avg_bound {m n bits i : ℕ} (a : Bank)
    (ha : ∀ j ≤ i, ∀ k < n, slot m (a j) k < 2^bits)
    {k : ℕ} (hk : k < n) :
    (∑ j ∈ range (i+1), i.choose j * slot m (a j) k) < 2^(i+bits) := by
  have hh : (∑ j ∈ range (i+1), i.choose j * slot m (a j) k) <
      ∑ j ∈ range (i+1), i.choose j * 2^bits := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact Nat.mul_lt_mul_of_pos_left (ha j hj' k hk) (Nat.choose_pos hj')
  rw [← sum_mul,Nat.sum_range_choose,← pow_add] at hh
  exact hh

theorem midpoint_slot {m n bits i : ℕ} (a : Bank)
    (ha : ∀ j ≤ i, ∀ k < n, slot m (a j) k < 2^bits)
    {W : ℕ → ℕ → ℕ} (hw : ∀ j ≤ i, W i j = i.choose j)
    (hi : i+bits ≤ m) {k : ℕ} (hk : k < n) :
    slot m (midpoint m n bits W a i) k =
      (∑ j ∈ range (i+1), i.choose j * slot m (a j) k) / 2^i := by
  have he : foldPlus (fun j => W i j * a j) (i+1) = ∑ j ∈ range (i+1), i.choose j*a j := by
    rw [foldPlus_eq]
    exact sum_congr rfl fun j hj => by rw [hw j (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [midpoint,he,suffix hi _ hk,slot_sum a (i.choose)
    (fun _ h => lt_of_lt_of_le (avg_bound a ha h) (Nat.pow_le_pow_right (by norm_num) hi)) hk]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
  exact avg_bound a ha hk

end Thomson.PackedShell
#print axioms Thomson.PackedShell.bit_price
#print axioms Thomson.PackedShell.midpoint_slot
