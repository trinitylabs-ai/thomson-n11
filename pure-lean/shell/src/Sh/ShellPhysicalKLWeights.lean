import ShellPhysicalKLCoef
import ShellPhysicalKLPackMath

namespace Thomson.PackedShell
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem weight_check : ∀ i j : Fin 21,
    matrix U i.val j.val * Nat.choose 20 j.val = scale * Nat.choose i.val j.val := by
  decide +kernel

theorem total_check : ∀ i : Fin 21,
    foldPlus (matrix U i.val) (i.val+1) + matrix U i.val 21 = gain := by
  decide +kernel

theorem total_sum {i : ℕ} (hi : i < 21) :
    (∑ j ∈ range (i+1), matrix U i j) + matrix U i 21 = gain := by
  rw [← foldPlus_eq]
  exact total_check ⟨i,hi⟩

theorem weight {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    matrix U i j * Nat.choose 20 j = scale * Nat.choose i j :=
  weight_check ⟨i,hi⟩ ⟨j,hj⟩

theorem slot_tile {m n b l : ℕ} (hl : l < n) (hb : b < 2^m) :
    slot m (tile m n b) l = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [slot_bits]
  by_cases hi : i < m
  · rw [tile_at hl hi hb];simp [hi]
  · simp [hi,Nat.testBit_lt_two_pow (hb.trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_gt hi)))]

theorem weighted {m n c i : ℕ} {x : Bank} {w : ℕ → ℕ}
    (hc : c < 2^m) (g : ℕ)
    (hs : (∑ j ∈ range (i+1), w j) + w 21 = gain)
    (hi : i < 21) (hf : gain*g ≤ 2^m)
    (hx : ∀ j ≤ i, ∀ k < n, slot m (x j) k < g)
    (hcg : c < g) {l : ℕ} (hl : l < n) :
    slot m ((∑ j ∈ range (i+1), w j * x j) + w 21*tile m n c) l =
      (∑ j ∈ range (i+1), w j * slot m (x j) l) + w 21*c := by
  let a j := if j = 21 then tile m n c else x j
  let s := insert 21 (range (i+1))
  have h21 : 21 ∉ range (i+1) := by simp [hi]
  have ha : ∀ j ∈ s, ∀ k < n, slot m (a j) k < g := by
    intro j hj k hk
    rcases mem_insert.mp hj with rfl|he
    · simp [a,slot_tile hk hc,hcg]
    · have hle := Nat.le_of_lt_succ (mem_range.mp he)
      simpa [a,show j ≠ 21 by omega] using hx j hle k hk
  have hp : (∑ j ∈ s, w j) = gain := by
    rw [show s = insert 21 (range (i+1)) by rfl,sum_insert h21,add_comm]
    exact hs
  have hh (k) (hk : k < n) : (∑ j ∈ s, w j*slot m (a j) k) < 2^m := by
    have h1 : (∑ j ∈ s, w j*slot m (a j) k) ≤ ∑ j ∈ s, w j*(g-1) :=
      sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (ha j hj k hk))
    rw [← sum_mul,hp] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show g-1 < g by omega) (by decide : 0 < gain)) hf)
  have h2 := slot_sum (s:=s) a w hh hl
  have he (f : ℕ → ℕ) : (∑ j ∈ range (i+1), w j*f (a j)) =
      ∑ j ∈ range (i+1), w j*f (x j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp [a,show j ≠ 21 by omega]
  rw [show s = insert 21 (range (i+1)) by rfl,sum_insert h21,sum_insert h21,
      show a 21 = tile m n c by simp [a],slot_tile hl hc,
      add_comm (w 21 * tile m n c),add_comm (w 21 * c)] at h2
  have hq : (∑ j ∈ range (i+1), w j * a j) = ∑ j ∈ range (i+1), w j*x j := he id
  rw [hq,he (fun z => slot m z l)] at h2
  exact h2

end Thomson.PackedShell
#print axioms Thomson.PackedShell.weight_check
#print axioms Thomson.PackedShell.total_check
#print axioms Thomson.PackedShell.weighted
