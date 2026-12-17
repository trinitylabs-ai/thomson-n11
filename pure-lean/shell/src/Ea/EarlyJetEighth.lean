import EarlyJetSeries
import Mathlib.Tactic.Linarith

/-! A dimension-aware summation bound. Each 8th-power price is paid
by assigning exactly 2 units to each endpoint's pure eighth power and
charging the mixed terms to the expansion of the global squared speed. -/
namespace Thomson.EarlyJet
open Finset
noncomputable section

def cross4 (s t : ℝ) := (s+t)^4 - s^4 - t^4

theorem eight (a b : ℝ) :
    (a+b)^8 ≤ 20 * cross4 (a^2) (b^2) + 2*a^8 + 2*b^8 := by
  rw [← sub_nonneg]
  have hid : 20 * cross4 (a^2) (b^2) + 2*a^8 + 2*b^8 - (a+b)^8 =
      (a^4 - 4*a^3*b)^2 + (b^4 - 4*b^3*a)^2 +
      (6*a^3*b - 14/3*a^2*b^2)^2 + (6*b^3*a - 14/3*a^2*b^2)^2 +
      (58/9)*(a^2*b^2)^2 := by unfold cross4; ring
  rw [hid]
  positivity

theorem cross4_merge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    cross4 a b + cross4 a c ≤ cross4 a (b+c) := by
  rw [← sub_nonneg, show cross4 a (b+c) - (cross4 a b + cross4 a c)
    = 12*a*b*c*(a+b+c) by unfold cross4; ring]
  positivity

variable {ι : Type} [LinearOrder ι]
theorem cross4_sum (s : Finset ι) (a : ℝ) (u : ι → ℝ) :
    ∑ i ∈ s, cross4 (a^2) (u i ^ 2) ≤ cross4 (a^2) (∑ i ∈ s, u i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [cross4]
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (add_le_add le_rfl ih).trans (cross4_merge (sq_nonneg _) (sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))

def edges (s : Finset ι) (g : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0

theorem edges_insert {s : Finset ι} {x : ι} (hx : x ∉ s) (g : ι → ι → ℝ)
    (hg : ∀ i j, g i j = g j i) :
    edges (insert x s) g = edges s g + ∑ i ∈ s, g x i := by
  unfold edges
  rw [sum_insert hx, sum_insert hx, if_neg (lt_irrefl x), zero_add]
  simp_rw [sum_insert hx, sum_add_distrib]
  rw [← add_assoc, ← sum_add_distrib, add_comm]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i hi
  have h : x ≠ i := fun e => hx (e.symm ▸ hi)
  rcases lt_or_gt_of_ne h with h|h
  · simp only [if_pos h, if_neg (not_lt_of_ge h.le), add_zero]
  · simp only [if_pos h, if_neg (not_lt_of_ge h.le), zero_add, hg i x]

def eighthBound (s : Finset ι) (u : ι → ℝ) :=
  20 * (∑ i ∈ s, u i ^ 2)^4 - (22 - 2*s.card) * (∑ i ∈ s, u i ^ 8)

theorem eight_row (s : Finset ι) (a : ℝ) (u : ι → ℝ) :
    ∑ i ∈ s, (a+u i)^8 ≤
    20 * cross4 (a^2) (∑ i ∈ s, u i^2) + 2*s.card*a^8 + 2*(∑ i ∈ s, u i^8) := by
  refine (sum_le_sum (fun i (_ : i ∈ s) => eight a (u i))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum]
  have hc := cross4_sum s a u
  linarith

theorem eighth_sum (s : Finset ι) (u : ι → ℝ) :
    edges s (fun i j => (u i + u j)^8) ≤ eighthBound s u := by
  induction s using Finset.induction_on with
  | empty => simp [edges,eighthBound]
  | @insert x s hx ih =>
    rw [edges_insert hx _ (fun i j => by rw [add_comm])]
    refine (add_le_add ih (eight_row s (u x) u)).trans (le_of_eq ?_)
    unfold eighthBound cross4
    rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    ring

theorem eighth_eleven (u : Fin 11 → ℝ) :
    edges univ (fun i j => (u i + u j)^8) ≤ 20 * (∑ i, u i ^ 2)^4 := by
  have h := eighth_sum univ u
  unfold eighthBound at h
  norm_num at h
  exact h

end
end Thomson.EarlyJet
