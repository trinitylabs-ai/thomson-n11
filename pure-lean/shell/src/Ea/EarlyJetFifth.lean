import EarlyJetScalar

/-! Sum fifth powers before invoking the chart, so that the aggregate
fifth-order loss is at most 109 r^5 in the full 11-site chart. -/
namespace Thomson.EarlyJet
open Finset
noncomputable section
namespace Fifth

def p (x : ℝ) := x^2 + x^3
def cross (a b : ℝ) := p (a+b) - p a - p b

theorem point (a b : ℝ) :
    (a+b)^5 ≤ 10*cross (a^2) (b^2) + p (a^2) + p (b^2) := by
  rw [← sub_nonneg]
  have hid : 10*cross (a^2) (b^2) + p (a^2) + p (b^2) - (a+b)^5 =
    ((a+b)^2 - (a+b)^3)^2/2 +
    ((a^2-2*a*b)^2 + (b^2-2*b*a)^2 + 26*(a*b)^2)/2 +
    ((a^3-3*a^2*b)^2+(b^3-3*b^2*a)^2+10*(a^2*b-a*b^2)^2+
      26*((a^2*b)^2+(a*b^2)^2))/2 := by unfold cross p; ring
  rw [hid]
  positivity

theorem merge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    cross a b + cross a c ≤ cross a (b+c) := by
  rw [← sub_nonneg, show cross a (b+c) - (cross a b + cross a c)
    = 6*a*b*c by unfold cross p; ring]
  positivity

variable {ι : Type} [LinearOrder ι]
theorem cross_sum (s : Finset ι) (a : ℝ) (u : ι → ℝ) :
    ∑ i ∈ s, cross (a^2) (u i ^ 2) ≤ cross (a^2) (∑ i ∈ s, u i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [cross,p]
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (add_le_add le_rfl ih).trans (merge (sq_nonneg _) (sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem fifth_row (s : Finset ι) (a : ℝ) (u : ι → ℝ) :
    ∑ i ∈ s, (a+u i)^5 ≤
    10 * cross (a^2) (∑ i ∈ s, u i^2) + s.card*p (a^2) + ∑ i ∈ s, p (u i^2) := by
  refine (sum_le_sum (fun i (_ : i ∈ s) => point a (u i))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hc := cross_sum s a u
  linarith

theorem fifth_sum (s : Finset ι) (u : ι → ℝ) :
    edges s (fun i j => (u i + u j)^5) ≤
      10 * p (∑ i ∈ s, u i ^ 2) - (11 - s.card) * (∑ i ∈ s, p (u i ^ 2)) := by
  induction s using Finset.induction_on with
  | empty => simp [edges,p]
  | @insert x s hx ih =>
    rw [edges_insert hx _ (fun i j => by rw [add_comm])]
    refine (add_le_add ih (fifth_row s (u x) u)).trans (le_of_eq ?_)
    unfold cross
    rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    ring

theorem eleven (u : Fin 11 → ℝ) (hu : (∑ i, u i ^ 2) ≤ frameHi) :
    edges univ (fun i j => (u i + u j)^5) ≤ 10*p frameHi := by
  have h := fifth_sum univ u
  norm_num only [card_univ, Fintype.card_fin, Nat.cast_ofNat, sub_self, zero_mul, sub_zero] at h
  have h₀ : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ h₀ hu 2) (pow_le_pow_left₀ h₀ hu 3)) (by norm_num))

def scalar : ℝ := allPrices 5 / 120

theorem body {d a r : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (ha : a ≤ allPrices 5) :
    a * maj (d*r) 5 ≤ scalar * r^5 * d^5 := by
  refine (mul_le_mul_of_nonneg_right ha (by unfold maj; positivity)).trans ?_
  unfold maj scalar
  rw [show ((5:ℕ).factorial : ℝ) = 120 by norm_num [Nat.factorial]]
  exact le_of_eq (by ring)

theorem accumulate (f g : Fin 11 → Fin 11 → ℝ) (s : Fin 11 → ℝ) (r : ℝ)
    (hs : (∑ i, s i ^ 2) ≤ frameHi) (hr : 0 ≤ r)
    (h : ∀ i j, i < j → f i j - scalar * r^5 * (s i + s j)^5 ≤ g i j) :
    edges univ f - 109 * r^5 ≤ edges univ g := by
  let q : Fin 11 → Fin 11 → ℝ := fun i j => (s i + s j)^5
  have hp : scalar * r^5 * edges univ q ≤ 109 * r^5 := by
    refine (mul_le_mul_of_nonneg_left (eleven s hs) (by unfold scalar allPrices; positivity)).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
    norm_num [p, frameHi, scalar, allPrices]
  refine (sub_le_sub_left hp _).trans ?_
  unfold edges
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij,if_pos hij,if_pos hij]
    exact h i j hij
  · simp only [if_neg hij, mul_zero, sub_zero, le_refl]

end Fifth
end
end Thomson.EarlyJet
