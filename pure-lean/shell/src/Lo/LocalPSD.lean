import BookTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The integer verifier encloses every Gram defect and accumulates
    absolute row sums. No correctness of a numerical eigensolver is assumed. -/
set_option Elab.async false
namespace LocalPSD
open Finset

theorem edge {e r : ℝ} (he : |e| ≤ r) (x y : ℝ) :
    -(r*x^2 + r*y^2) ≤ 2*(x*e*y) := by
  obtain ⟨l,h⟩ := abs_le.mp he
  have a := mul_nonneg (show 0 ≤ r + e by linarith) (sq_nonneg (x+y))
  have b := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-y))
  linarith

variable {n k : Nat}

def quad (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

def gram (L : Fin n → Fin k → ℝ) (i j : Fin n) : ℝ :=
  ∑ t, L i t * L j t

theorem gram_nonneg (L : Fin n → Fin k → ℝ) (x : Fin n → ℝ) :
    0 ≤ quad (gram L) x := by
  have eq : quad (gram L) x = ∑ t, (∑ i, x i * L i t)^2 := by
    unfold quad gram
    simp only [pow_two, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro j _
    ring
  rw [eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- Each diagonal has its own shift. A zero inactive row needs no shift. -/
theorem repaired (A : Fin n → Fin n → ℝ) (L : Fin n → Fin k → ℝ)
    (R : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (sym : ∀ i j, R i j = R j i)
    (err : ∀ i j, |A i j - gram L i j| ≤ R i j)
    (charge : ∀ i, (∑ j, R i j) ≤ b i)
    (x : Fin n → ℝ) :
    0 ≤ quad A x + ∑ i, b i * (x i)^2 := by
  have h : (∑ i, ∑ j, - (R i j * (x i)^2 + R i j * (x j)^2)) ≤
      ∑ i, ∑ j, 2 * (x i * (A i j - gram L i j) * x j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => edge (err i j) (x i) (x j)
  have hs : (∑ i, ∑ j, R i j * (x j)^2) = ∑ i, ∑ j, R i j * (x i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  have hb : (∑ i, ∑ j, R i j * (x i)^2) ≤ ∑ i, b i * (x i)^2 := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (charge i) (sq_nonneg _)
  simp only [sum_neg_distrib, sum_add_distrib, hs, mul_sub, sub_mul, sum_sub_distrib] at h
  simp only [← mul_sum] at h
  have g := gram_nonneg L x
  unfold quad at *
  linarith only [g,h,hb]

theorem weighted (delta x radius : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ radius i) :
    |∑ i, delta i * x i| ≤ ∑ i, |delta i| * radius i := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

/-- Consume a template with the signed constant outside the absolute sum. -/
theorem objective (p : FeeBook.Piece) (i : Nat) (hc : 3 ≤ FeeBook.code p i)
    (target old actual m d s f rowError : ℝ)
    (fits : ∀ v, FeeBook.book[FeeBook.code p i - 3]? = some v → FeeBook.Fits v m d s f)
    (delta x radius : Fin n → ℝ)
    (hx : ∀ j, |x j| ≤ radius j)
    (hs : (∑ j, |delta j| * radius j) ≤ s)
    (hf : rowError ≤ f)
    (ho : target + m ≤ old)
    (hnew : old - (d + (∑ j, delta j * x j) + rowError) ≤ actual) :
    target < actual := by
  have budget := FeeBook.changed p i hc m d s f fits
  have cost := (le_abs_self _).trans ((weighted delta x radius hx).trans hs)
  linarith only [budget, cost, hf, ho, hnew]

#print axioms repaired
#print axioms weighted
#print axioms objective
end LocalPSD
