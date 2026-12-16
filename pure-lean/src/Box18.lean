import Face18

/-! Integer rejection of a closed Q72 box on three face dots.
Shift each dot by the common height squared and clear the denominator.
The product term has its maximum at a corner. Each subtracted square
is bounded below by the squared distance of its interval from zero. -/
namespace Thomson.Graph18
namespace Box18

def off (a : ℤ) : ℤ := 100000000 * a - 6222^2 * 2^72

def cap : ℤ := (100000000 - 6222^2) * 2^72

def near (a b : ℤ) : ℤ := max 0 (max a (-b))

def prodHi (a b c d e f : ℤ) : ℤ :=
  max (max (max (a*c*e) (a*c*f)) (max (a*d*e) (a*d*f)))
      (max (max (b*c*e) (b*c*f)) (max (b*d*e) (b*d*f)))

private theorem endBound {x a b : ℝ} (h : a ≤ x ∧ x ≤ b) (u : ℝ) :
    u*x ≤ max (u*a) (u*b) := by
  rcases le_total 0 u with hp | hn
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hp)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hn)

private theorem middleBound {x a b : ℝ} (h : a ≤ x ∧ x ≤ b) (u v : ℝ) :
    u*x*v ≤ max (u*a*v) (u*b*v) := by
  rw [mul_right_comm u x v, mul_right_comm u a v, mul_right_comm u b v]
  exact endBound h (u*v)

theorem prodBound {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d)
    (hz : (e : ℝ) ≤ z ∧ z ≤ f) :
    x*y*z ≤ (prodHi a b c d e f : ℝ) := by
  unfold prodHi
  push_cast
  have yz (u : ℝ) := (middleBound hy u z).trans
    (max_le_max (endBound hz (u*c)) (endBound hz (u*d)))
  have first := middleBound hx y z
  rw [mul_comm y x, mul_comm y (a : ℝ), mul_comm y (b : ℝ)] at first
  exact first.trans (max_le_max (yz a) (yz b))

theorem sqBound {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x ∧ x ≤ b) :
    (near a b : ℝ)^2 ≤ x^2 := by
  unfold near
  push_cast
  have hm : max 0 (max (a : ℝ) (-(b : ℝ))) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hm 2

noncomputable def scale (x : ℝ) : ℝ := 100000000 * (x * 2^72) - 6222^2 * 2^72

theorem scaleBound {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x * 2^72 ∧ x * 2^72 ≤ b) :
    (off a : ℝ) ≤ scale x ∧ scale x ≤ off b := by
  unfold scale off
  push_cast
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left h.1 (by norm_num)) (by norm_num),
         sub_le_sub (mul_le_mul_of_nonneg_left h.2 (by norm_num)) (by norm_num)⟩

theorem scaleGram {x y z : ℝ} (h : 0 ≤ shifted h18 x y z) :
    (cap : ℝ) * (scale x ^ 2 + scale y ^ 2 + scale z ^ 2) ≤
      (cap : ℝ)^3 + 2 * (scale x * scale y * scale z) := by
  apply sub_nonneg.mp
  have e : (cap : ℝ)^3 + 2 * (scale x * scale y * scale z) -
      (cap : ℝ) * (scale x ^ 2 + scale y ^ 2 + scale z ^ 2) =
      (100000000 * 2^72)^3 * shifted h18 x y z := by
    unfold scale cap shifted h18
    push_cast
    ring
  rw [e]
  exact mul_nonneg (by positivity) h

theorem accept {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ scale x ∧ scale x ≤ b)
    (hy : (c : ℝ) ≤ scale y ∧ scale y ≤ d)
    (hz : (e : ℝ) ≤ scale z ∧ scale z ≤ f)
    (h : 0 ≤ shifted h18 x y z) :
    cap * (near a b ^ 2 + near c d ^ 2 + near e f ^ 2) ≤
      cap^3 + 2 * prodHi a b c d e f := by
  have hcap : 0 ≤ (cap : ℝ) := by norm_num [cap]
  have hl := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (sqBound hx) (sqBound hy)) (sqBound hz)) hcap
  have hu := add_le_add_right
    (mul_le_mul_of_nonneg_left (prodBound hx hy hz) (by norm_num : (0 : ℝ) ≤ 2))
    ((cap : ℝ)^3)
  exact_mod_cast hl.trans ((scaleGram h).trans hu)

end Box18
open Box18

def bad (l1 u1 l2 u2 l3 u3 : ℤ) : Bool :=
  let a := off l1
  let b := off u1
  let c := off l2
  let d := off u2
  let e := off l3
  let f := off u3
  decide (cap^3 + 2 * prodHi a b c d e f <
    cap * (near a b ^ 2 + near c d ^ 2 + near e f ^ 2))

theorem bad_sound {l1 u1 l2 u2 l3 u3 : ℤ} {x y z : ℝ}
    (hx : (l1 : ℝ) ≤ x * 2^72 ∧ x * 2^72 ≤ u1)
    (hy : (l2 : ℝ) ≤ y * 2^72 ∧ y * 2^72 ≤ u2)
    (hz : (l3 : ℝ) ≤ z * 2^72 ∧ z * 2^72 ≤ u3)
    (h : 0 ≤ shifted h18 x y z)
    (hb : bad l1 u1 l2 u2 l3 u3 = true) : False := by
  unfold bad at hb
  exact not_lt_of_ge (accept (scaleBound hx) (scaleBound hy) (scaleBound hz) h)
    (of_decide_eq_true hb)

-- A strictly negative determinant and a determinant equal to zero.
example : bad 0 0 0 0 0 0 = true := by decide +kernel
example : bad (2^72) (2^72) 0 0 0 0 = false := by decide +kernel

end Thomson.Graph18

#print axioms Thomson.Graph18.bad_sound
