import ShellPhysicalKLScan
import ShellPhysicalKLSignedRows
namespace Thomson.PackedShell
open Finset
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

abbrev Tensor := ℕ → ℕ → ℕ → ℕ → ℝ

def eval4 (A B C D : weights) (f : Tensor) :=
  line A (fun i => line B (fun j => line C (fun k => line D (f i j k))))

theorem eval4_id {a : Bank} (h : Fits 166 9261 (2^50) a) (x y z t : ℝ) :
    eval4 (B x) (B y) (B z) (B t) (read4 a) =
      (scale:ℝ)^4 * eval4 (P x) (P y) (P z) (P t) (read0 a) := by
  calc
    _ = scale * eval4 (B x) (B y) (B z) (P t) (read3 a) := by
      unfold eval4
      apply line_extend';intro i hi
      apply line_extend';intro j hj
      apply line_extend';intro k hk
      exact step4 h hi hj hk t
    _ = scale * (scale * eval4 (B x) (B y) (P z) (P t) (read2 a)) := by
      congr 1
      unfold eval4
      apply line_extend';intro i hi
      apply line_extend';intro j hj
      apply line_extend;intro l hl
      exact step3 h hi hj hl z
    _ = scale * (scale * (scale * eval4 (B x) (P y) (P z) (P t) (read1 a))) := by
      congr 1;congr 1
      unfold eval4
      apply line_extend';intro i hi
      apply line_extend;intro k hk
      apply line_extend;intro l hl
      exact step2 h hi hk hl y
    _ = scale * (scale * (scale * (scale * eval4 (P x) (P y) (P z) (P t) (read0 a)))) := by
      congr 1;congr 1;congr 1
      unfold eval4
      apply line_extend;intro j hj
      apply line_extend;intro k hk
      apply line_extend;intro l hl
      exact step1 h hj hk hl x
    _ = _ := by ring

theorem coeff_bound {a : Bank} (h : Fits 166 9261 (2^50) a)
    {goal : ℕ} (hg : goal ≤ 2^40) {i : ℕ} (hi : i < 21) (hp : trial a i goal = true)
    {j k l : ℕ} (hj : j < 21) (hk : k < 21) (hl : l < 21) :
    (scale:ℝ)^4 * goal ≤ read4 a i j k l := by
  have hc : 2^162+scale^4*goal ≤ 2^165 := by
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _) (by decide +kernel)
  have he : under 166 441 165 21 (2^162+scale^4*goal) (level3 a i) = true := hp
  have hs := under_le (by decide) hc (by decide) (fit3 h hi) he hl
    (show 21*k+j < 441 by omega)
  unfold read4 val
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast hs

def price (a : Bank) (x y z t : ℝ) :=
  eval4 (P x) (P y) (P z) (P t) (read0 a)

theorem slab_to_real {a : Bank} (h : Fits 166 9261 (2^50) a)
    {goal : ℕ} (hg : goal ≤ 2^40) (hp : ∀ i < 21, trial a i goal = true)
    {x y z t : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (goal:ℝ) ≤ price a x y z t := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale^4 by unfold scale;norm_num)
  rw [price,← eval4_id h]
  unfold eval4 B
  apply line_cost _ hx;intro i hi
  apply line_cost _ hy;intro j hj
  apply line_cost _ hz;intro k hk
  apply line_cost _ ht;intro l hl
  exact coeff_bound h hg hi (hp i hi) hj hk hl

theorem fits_test {x : Bank} (h : ∀ i < 21, fitsCheck x i = true) :
    Fits 166 9261 (2^50) x := by
  intro i hi k hk
  have he : x i &&& tile 166 9261 (2^51-1) = x i := eq_of_beq (h i hi)
  have hh := suffix (m:=166) (k:=0) (b:=51) (by decide) (x i) hk
  rw [Nat.shiftRight_zero,he,pow_zero,Nat.div_one] at hh
  rw [hh]
  exact Nat.mod_lt _ (by decide)

theorem signed_slot {p q : Bank} (flag i k : ℕ) (h : ∀ j < 166,
    (oddMask flag i).testBit (166*k+j) = false) :
    slot 166 (signed p q flag i) k = slot 166 (p i) k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [slot_bits,slot_bits]
  by_cases hj : j < 166
  · simp [signed,h j hj]
  · simp [hj]

theorem signed_fit {p q : Bank} (hp : ∀ i < 21, fitsCheck p i = true)
    (hq : ∀ i < 21, fitsCheck q i = true) (flag : ℕ) :
    Fits 166 9261 (2^50) (signed p q flag) := by
  apply fits_test
  intro i hi
  apply beq_iff_eq.mpr
  have ht : p i &&& tile 166 9261 (2^51-1) = p i := eq_of_beq (hp i hi)
  have hu : q i &&& tile 166 9261 (2^51-1) = q i := eq_of_beq (hq i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  have he := congrArg (fun v : ℕ => v.testBit j) ht
  have hf := congrArg (fun v : ℕ => v.testBit j) hu
  simp only [signed,Nat.testBit_and,Nat.testBit_xor] at he hf ⊢
  cases e : (tile 166 9261 (2^51-1)).testBit j
  · rw [e,Bool.and_false] at he hf
    simp [← he,← hf]
  · simp

end
end Thomson.PackedShell
#print axioms Thomson.PackedShell.slab_to_real
#print axioms Thomson.PackedShell.signed_fit
