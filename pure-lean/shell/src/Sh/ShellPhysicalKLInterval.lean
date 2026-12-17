import ShellPhysicalKLOdd
namespace Thomson.PackedShell
open Finset
noncomputable section
set_option maxHeartbeats 3000000

def flag (a b c d : Bool) : ℕ := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

theorem flag_bits : ∀ a b c d : Bool, flag a b c d < 16 ∧
    (flag a b c d).testBit 0 = a ∧ (flag a b c d).testBit 1 = b ∧
    (flag a b c d).testBit 2 = c ∧ (flag a b c d).testBit 3 = d := by
  decide +kernel

def choice (x y z t : ℝ) := flag (decide (x<0)) (decide (y<0)) (decide (z<0)) (decide (t<0))
def eps (b : Bool) : ℝ := if b then -1 else 1

theorem eps_xor (a b : Bool) : eps (a ^^ b) = eps a * eps b := by
  cases a <;> cases b <;> norm_num [eps]

theorem pow_sign (x : ℝ) (i : ℕ) :
    x ^ i = eps (decide (x<0) && decide (i%2=1)) * |x|^i := by
  by_cases hx : x < 0
  · have h1 : x = -1 * |x| := by rw [abs_of_neg hx];ring
    rw [show x ^ i = (-1:ℝ)^i * |x|^i by rw [← mul_pow,← h1]]
    by_cases h : i%2=1
    · have he : Odd i := Nat.odd_iff.mpr h
      simp [eps,hx,h,he.neg_one_pow]
    · have he : Even i := Nat.even_iff.mpr (by omega)
      simp [eps,hx,h,he.neg_one_pow]
  · simp [eps,hx,abs_of_nonneg (le_of_not_gt hx)]

theorem term_sign (x y z t a : ℝ) (i j k l : ℕ) :
    x^i * (y^j * (z^k * (t^l*a))) =
      |x|^i * (|y|^j * (|z|^k * (|t|^l*(eps (flip (choice x y z t) i j k l)*a)))) := by
  obtain ⟨_,h0,h1,h2,h3⟩ := flag_bits (decide (x<0)) (decide (y<0)) (decide (z<0)) (decide (t<0))
  rw [pow_sign x,pow_sign y,pow_sign z,pow_sign t]
  simp only [choice,flip,h0,h1,h2,h3,eps_xor]
  ring

def bounds (p q : Bank) (v : Tensor) :=
  ∀ i < 21, ∀ j < 21, ∀ k < 21, ∀ l < 21,
    read0 p i j k l ≤ v i j k l ∧ read0 q i j k l ≤ -v i j k l

def poly (v : Tensor) (x y z t : ℝ) :=
  eval4 (P x) (P y) (P z) (P t) v

theorem signed_lower {p q : Bank} {v : Tensor} (h : bounds p q v) (x y z t : ℝ) :
    price (signed p q (choice x y z t)) |x| |y| |z| |t| ≤ poly v x y z t := by
  simp only [price,poly,eval4,line,P,mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
  rw [term_sign x y z t,signed_read _ _ _ _ (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)]
  have hh := h i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk) l (mem_range.mp hl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases e : flip (choice x y z t) i j k l
  · simpa [eps] using hh.1
  · simpa [eps] using hh.2

theorem polynomial_guard {p q : Bank} {v : Tensor} (h : bounds p q v) {g : ℝ}
    (hp : ∀ f < 16, ∀ x y z t : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      z ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 → g ≤ price (signed p q f) x y z t)
    {x y z t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (ht : |t| ≤ 1) :
    g ≤ poly v x y z t := by
  exact le_trans (hp _ (flag_bits _ _ _ _).1 _ _ _ _
    ⟨abs_nonneg _,hx⟩ ⟨abs_nonneg _,hy⟩ ⟨abs_nonneg _,hz⟩ ⟨abs_nonneg _,ht⟩)
    (signed_lower h x y z t)

end
end Thomson.PackedShell
#print axioms Thomson.PackedShell.polynomial_guard
