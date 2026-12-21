import HCode
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
namespace Deep
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1200
def stream (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, 2^(1088*i) * f i
theorem stream_succ (n : ℕ) (f : ℕ → ℕ) :
    stream (n+1) f = 2^1088 * stream n (fun i => f (i+1)) + f 0 := by
  unfold stream
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,one_mul]
  refine congrArg (fun r : ℕ => r + f 0) ?_
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.pow_add, Nat.mul_assoc]
theorem stream_bit (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^1088) (i : ℕ) (hi : i < n) :
    (stream n f).testBit (1088*i+1087) = (f i).testBit 1087 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [stream_succ, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => rfl
    | succ i =>
      rw [if_neg (by omega), show 1088*(i+1)+1087-1088 = 1088*i+1087 by omega]
      exact ih (fun j => f (j+1)) (fun j hj => h _ (by omega)) i (by omega)
theorem mask_eq (j : ℕ) : Deep.mask j = stream (2^j) (fun _ => 2^1087) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Deep.mask, ih, Nat.pow_succ 2 j, Nat.mul_two (2^j)]
    change stream (2^j) _ + ((stream (2^j) (fun _ => 2^1087)) <<< (1088 * 2^j)) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (stream _ _)]
    unfold stream
    rw [sum_range_add, Finset.mul_sum]
    refine congrArg (fun r : ℕ => (∑ i ∈ range (2^j), 2^(1088*i) * 2^1087) + r) ?_
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc]

def digits (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, (2:ℤ)^(1088*i)*f i
def pass15 (p : Int) : Bool :=
  let m := Deep.mask 15
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
theorem slots_nonnegative (f : ℕ → ℤ)
    (small : ∀ i < (2^15), (f i).natAbs < 2^1087)
    (ok : Deep.pass15 (digits (2^15) f) = true) (i : ℕ) (hi : i < (2^15)) : 0 ≤ f i := by
  let g := fun i => (f i + 2^1087).toNat
  let b := fun _ : ℕ => (2:ℕ)^1087
  have g0 (j : ℕ) (hj : j < (2^15)) : 0 ≤ f j + 2^1087 := by
    have := small j hj
    norm_num at this ⊢; omega
  have gb (j : ℕ) (hj : j < (2^15)) : g j < 2^1088 := by
    have := small j hj
    dsimp [g]
    norm_num at this ⊢; omega
  have me : Deep.mask 15 = stream (2^15) b := mask_eq 15
  have hpack : digits (2^15) f + (↑(Deep.mask 15) : ℤ) = ↑(stream (2^15) g) := by
    rw [me]
    unfold digits stream
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have gc : (g j : ℤ) = f j + 2^1087 := Int.toNat_of_nonneg (g0 _ (mem_range.mp hj))
    rw [gc]
    change 2^(1088*j)*f j + 2^(1088*j)*((↑(2^1087:ℕ)):ℤ) = 2^(1088*j)*(f j+2^1087)
    rw [Int.natCast_pow,show (↑(2:ℕ):ℤ) = 2 by rfl]
    ring
  unfold Deep.pass15 at ok
  have h := Nat.eq_of_beq_eq_true ok
  change (digits (2^15) f + (↑(Deep.mask 15):ℤ)).toNat &&& Deep.mask 15 = Deep.mask 15 at h
  rw [hpack,Int.toNat_natCast,me] at h
  have a := congrArg (fun x : ℕ => x.testBit (1088*i+1087)) h
  change ((stream (2^15) g) &&& (stream (2^15) b)).testBit (1088*i+1087) = (stream (2^15) b).testBit (1088*i+1087) at a
  rw [Nat.testBit_and,stream_bit _ _ gb i hi,stream_bit _ b (by intros;exact (by decide : (2:ℕ)^1087 < 2^1088)) i hi] at a
  by_contra ht
  have hlt : g i < 2^1087 := by dsimp [g];norm_num;omega
  rw [Nat.testBit_lt_two_pow hlt] at a
  change (false && (2^1087:ℕ).testBit 1087) = (2^1087:ℕ).testBit 1087 at a
  simp only [Nat.testBit_two_pow,decide_true, Bool.false_and, Bool.false_eq_true] at a
end Deep
#print axioms Deep.slots_nonnegative
