import EarlyJetSeries
import EarlyPairSound

/-! Taylor prices of arbitrary SL4 contact cubics. The coefficients below
are in the pair DOT, after the exact x=2−2t change of variables. -/
namespace Thomson.EarlyJet
open Finset EarlyPair
noncomputable section

structure Cubic where
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ

def Cubic.ev (b : Cubic) (x : ℝ) := b.b0 + b.b1*x + b.b2*x^2 + b.b3*x^3
def Cubic.change (a0 a1 a2 a3 : ℝ) : Cubic :=
  ⟨a0 + 2*a1 + 4*a2 + 8*a3, -2*a1 - 8*a2 - 24*a3, 4*a2 + 24*a3, -8*a3⟩

theorem Cubic.change_ev (a0 a1 a2 a3 t : ℝ) :
    (change a0 a1 a2 a3).ev t =
    a0 + a1*(2-2*t) + a2*(2-2*t)^2 + a3*(2-2*t)^3 := by
  unfold change ev
  dsimp
  ring

def contact (a b : ℝ) : Cubic :=
  let e := a+b
  let f := a*b
  let d := 2*e^3*f^3
  Cubic.change (cubA0 e f/d) (cubA1 e f/d) (cubA2 e f/d) (cubA3 e f/d)

theorem contact_ev (a b t : ℝ) : (contact a b).ev t = pairCubic a b t := by
  unfold contact
  dsimp only
  rw [Cubic.change_ev]
  unfold pairCubic cubicInX
  simp only [div_mul_eq_mul_div, ← add_div]

def Cubic.jet (b : Cubic) (c : Series) : Series := fun k =>
  (if k = 0 then b.b0 else 0) + b.b1 * c k +
  b.b2 * conv c c k + b.b3 * conv c (conv c c) k

def Cubic.loss (b : Cubic) (n : ℕ) :=
  |b.b1| + |b.b2| * 2^n + |b.b3| * 3^n

theorem Cubic.jet_tval (b : Cubic) (c : Series) {n : ℕ} (hn : 0 < n) (r : ℝ) :
    tval (b.jet c) r n = b.b0 + b.b1 * tval c r n +
    b.b2 * tval (conv c c) r n + b.b3 * tval (conv c (conv c c)) r n := by
  have h : ∑ k ∈ range n, (if k = 0 then b.b0 else 0) * r ^ k = b.b0 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp
    · intro i _ hi
      simp [hi]
  unfold tval jet
  simp only [add_mul, sum_add_distrib, h, mul_assoc, ← mul_sum]

theorem Cubic.approx {r p x : ℝ} {a : Series} (b : Cubic)
    (ha : Approx x a r p) (hc : ∀ i, |a i| ≤ maj p i)
    (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    |b.ev x - tval (b.jet a) r n| ≤ b.loss n * maj (p*r) n := by
  have h2 := ha.mul ha hc hr n
  have h3 := ha.mul (ha.mul ha hc hr) hc hr n
  rw [← sq, show (p+p)*r = 2*(p*r) by ring, maj, mul_pow, mul_div_assoc] at h2
  rw [show x*(x*x) = x^3 by ring, show (p+(p+p))*r = 3*(p*r) by ring,
    maj, mul_pow, mul_div_assoc] at h3
  rw [jet_tval b a hn, ev, show
      b.b0 + b.b1*x + b.b2*x^2 + b.b3*x^3 -
        (b.b0 + b.b1 * tval a r n + b.b2 * tval (conv a a) r n +
          b.b3 * tval (conv a (conv a a)) r n) =
      b.b1*(x - tval a r n) + b.b2*(x^2 - tval (conv a a) r n) +
        b.b3*(x^3 - tval (conv a (conv a a)) r n) by ring]
  rw [loss, add_mul, add_mul, mul_assoc |b.b2|, mul_assoc |b.b3|]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha n) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem Cubic.lower {r p x : ℝ} {a : Series} (b : Cubic)
    (ha : Approx x a r p) (hc : ∀ i, |a i| ≤ maj p i)
    (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    tval (b.jet a) r n - b.loss n * maj (p*r) n ≤ b.ev x := by
  have h := (abs_le.mp (b.approx ha hc hr hn)).1
  linarith

/-- Higher coefficients can be priced in the sum or separately pair by pair. -/
def tax (a : Series) (r : ℝ) (k n : ℕ) : ℝ :=
  ∑ m ∈ Ico k n, |a m| * r^m

theorem keep (a : Series) {r : ℝ} (hr : 0 ≤ r) {k n : ℕ} (h : k ≤ n) :
    tval a r k - tax a r k n ≤ tval a r n := by
  unfold tval tax
  rw [← sum_range_add_sum_Ico _ h]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro m _
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hr _)

end
end Thomson.EarlyJet
