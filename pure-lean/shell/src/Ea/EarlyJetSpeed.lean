import EarlyJetCubic

/-! Pointwise majorants on the four Taylor channels of PairDot.coef. -/
namespace Thomson.EarlyJet
open Finset
noncomputable section
abbrev Channels := ℝ × ℝ × ℝ × ℝ

def step (u v : ℝ) (z : Channels) : Channels :=
  (z.2.1 + z.2.2.1, -u * z.1 + z.2.2.2, -v * z.1 + z.2.2.2,
    -u * z.2.2.1 - v * z.2.1)

def reads (z : ℕ → Channels) (k : ℕ) : ℝ := (z k).1 / k.factorial

def Band (a b t : ℝ) (z : Channels) : Prop :=
  |z.1| ≤ t ∧ |z.2.1| ≤ a * t ∧ |z.2.2.1| ≤ b * t ∧ |z.2.2.2| ≤ a*b*t

private theorem mv {a x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) :
    |-(a^2)*x + y| ≤ a^2*u + v := by
  refine (abs_add_le _ _).trans (add_le_add ?_ hy)
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem Band.next {x : Channels} {a b t : ℝ} (h : Band a b t x) :
    Band a b (t*(a+b)) (step (a^2) (b^2) x) := by
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  unfold Band step
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    exact le_of_eq (by ring)
  · exact (mv (a := a) h₀ h₃).trans (le_of_eq (by ring))
  · exact (mv (a := b) h₀ h₃).trans (le_of_eq (by ring))
  · have hh : |-(b^2)*x.2.1| ≤ b^2*(a*t) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    rw [sub_eq_add_neg, ← neg_mul]
    exact (mv (a := a) h₂ hh).trans (le_of_eq (by ring))

theorem majorant {z : ℕ → Channels} {a b : ℝ} (hz : Band a b 1 (z 0))
    (hstep : ∀ i, z (i+1) = step (a^2) (b^2) (z i)) :
    ∀ k, |reads z k| ≤ maj (a+b) k := by
  have h : ∀ k, Band a b ((a+b)^k) (z k) := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ, hstep]; exact ih.next
  intro k
  unfold reads maj
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (h k).1 (Nat.cast_nonneg _)

theorem initial {a b x y z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    Band a b 1 (x, a*y, b*z, a*b*w) := by
  unfold Band
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact ⟨hx, mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb,
    mul_le_mul_of_nonneg_left hw (mul_nonneg ha hb)⟩

/-- Specialize the pointwise tail to a common speed bound, leaving the
    degrees k,...,n−1 explicit for the low-dimensional polynomial check. -/
theorem lower_bound {r x p m : ℝ} {c : Series} (b : Cubic)
    (ha : Approx x c r p) (hc : ∀ i, |c i| ≤ maj p i)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hm : p ≤ m)
    {k n : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    tval (b.jet c) r k - tax (b.jet c) r k n - b.loss n * maj (m*r) n ≤ b.ev x := by
  refine le_trans (sub_le_sub (keep _ hr hkn) ?_) (b.lower ha hc hr hn)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Cubic.loss; positivity)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hp hr) (mul_le_mul_of_nonneg_right hm hr) n)
    (Nat.cast_nonneg _)

end
end Thomson.EarlyJet
