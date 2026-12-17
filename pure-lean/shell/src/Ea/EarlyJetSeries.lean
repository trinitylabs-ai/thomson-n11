import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Multiply two Taylor series with pre-priced, pointwise remainders.
    No infinite expansions or assumptions on smoothness are needed here. -/
namespace Thomson.EarlyJet
open Finset
noncomputable section

abbrev Series := ℕ → ℝ
def tval (a : Series) (r : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, a k * r ^ k
def conv (a b : Series) (k : ℕ) : ℝ := ∑ i ∈ range (k+1), a i * b (k-i)
def maj (q : ℝ) (k : ℕ) : ℝ := q^k / k.factorial
def Approx (x : ℝ) (a : Series) (r p : ℝ) : Prop :=
  ∀ n, |x - tval a r n| ≤ maj (p*r) n

theorem tval_succ (a : Series) (r : ℝ) (n : ℕ) :
    tval a r (n+1) = tval a r n + a n * r ^ n := sum_range_succ _ _

theorem conv_tval (a b : Series) (r : ℝ) (n : ℕ) :
    tval (conv a b) r n = ∑ i ∈ range n, a i * r ^ i * tval b r (n-i) := by
  induction n with
  | zero => simp [tval]
  | succ n ih =>
    rw [tval_succ, ih, conv, sum_mul]
    have h : (∑ i ∈ range n, a i * r ^ i * tval b r (n-i)) =
        ∑ i ∈ range (n+1), a i * r ^ i * tval b r (n-i) := by
      rw [sum_range_succ]
      simp [tval]
    rw [h, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.succ_sub hi', tval_succ]
    have hh : r^i * r^(n-i) = r^n := by rw [← pow_add, Nat.add_sub_of_le hi']
    linear_combination -a i * b (n-i) * hh

theorem maj_conv (p q : ℝ) (n : ℕ) :
    maj p n + ∑ i ∈ range n, maj p i * maj q (n-i) = maj (p+q) n := by
  have h : (∑ i ∈ range (n+1), maj p i * maj q (n-i)) = maj (p+q) n := by
    unfold maj
    rw [add_pow, div_eq_mul_inv _ (n.factorial : ℝ), sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    have hfac : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.le_of_lt_succ (mem_range.mp hi))
    have x : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have y : (0:ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have z : (0:ℝ) < (n-i).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
    rw [← hfac]
    ring
  rw [sum_range_succ] at h
  simpa [maj, add_comm] using h

theorem Approx.mul {x y p q r : ℝ} {a b : Series}
    (ha : Approx x a r p) (hb : Approx y b r q)
    (hcoef : ∀ i, |a i| ≤ maj p i) (hr : 0 ≤ r) :
    Approx (x*y) (conv a b) r (p+q) := by
  intro n
  have hy : |y| ≤ 1 := by simpa [tval, maj] using hb 0
  have he : x*y - tval (conv a b) r n =
      (x - tval a r n)*y + ∑ i ∈ range n, a i * r^i * (y - tval b r (n-i)) := by
    rw [conv_tval, sub_mul]
    unfold tval
    simp only [mul_sub, sum_sub_distrib, sum_mul]
    ring
  rw [he, add_mul, ← maj_conv]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (by rw [mul_one]; exact ha n)
  · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    intro i _
    have h : |a i * r ^ i| ≤ maj (p*r) i := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr i)]
      refine le_trans (mul_le_mul_of_nonneg_right (hcoef i) (pow_nonneg hr _)) ?_
      unfold maj
      rw [mul_pow, div_mul_eq_mul_div]
    rw [abs_mul]
    exact mul_le_mul h (hb _) (abs_nonneg _) ((abs_nonneg _).trans h)

end
end Thomson.EarlyJet
