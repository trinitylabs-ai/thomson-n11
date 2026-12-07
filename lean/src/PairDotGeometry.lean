import Mathlib
import PairTangentMinorant
import PairDotTaylor

/-!
# The pair dot product of two great-circle motions, and composition with a cubic

Step (2) of the shell argument, pieces 1 and 2.

* `pair_dot_taylor`: for orthonormal pairs `(a, e)` and `(b, f)` in `ℝ³` and speeds `α, β ≥ 0`,
  the dot product of `a cos(αs) + e sin(αs)` and `b cos(βs) + f sin(βs)` differs from its
  Taylor polynomial (coefficients from the polynomial recursion `coef`) by at most
  `((α+β) s)^N / N!`.  This is `PairDot.dot_taylor_A` applied to the actual geometry.
* `cubic_lipschitz`: replacing the argument of a cubic polynomial changes its value by at most
  the change of the argument times an explicit constant.

No numerical certificate is used.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace PairDot
open Thomson

/-- Point of the great circle through `u` with unit direction `v`. -/
noncomputable def rot (u v : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  fun k => u k * Real.cos θ + v k * Real.sin θ

theorem rot_unit {u v : Fin 3 → ℝ} (hu : (∑ k, (u k) ^ 2) = 1) (hv : (∑ k, (v k) ^ 2) = 1)
    (huv : dot u v = 0) (θ : ℝ) : (∑ k, (rot u v θ k) ^ 2) = 1 := by
  simp only [rot, dot, Fin.sum_univ_three] at *
  linear_combination (Real.cos θ) ^ 2 * hu + (Real.sin θ) ^ 2 * hv
    + 2 * Real.cos θ * Real.sin θ * huv + Real.sin_sq_add_cos_sq θ

theorem abs_dot_le_one {p q : Fin 3 → ℝ} (hp : (∑ k, (p k) ^ 2) = 1)
    (hq : (∑ k, (q k) ^ 2) = 1) : |dot p q| ≤ 1 := by
  simp only [dot, Fin.sum_univ_three] at *
  have lag : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ^ 2
      = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
        - ((p 0 * q 1 - p 1 * q 0) ^ 2 + (p 0 * q 2 - p 2 * q 0) ^ 2
            + (p 1 * q 2 - p 2 * q 1) ^ 2) := by ring
  rw [hp, hq] at lag
  have hsq : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 1 * q 2 - p 2 * q 1)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + 1)],
    by nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 - 1)]⟩

/-- The four-term trigonometric form of all the dot products involved. -/
noncomputable def Fgen (q0 q1 q2 q3 al be s : ℝ) : ℝ :=
  q0 * (Real.cos (al * s) * Real.cos (be * s)) + q1 * (Real.sin (al * s) * Real.cos (be * s))
    + q2 * (Real.cos (al * s) * Real.sin (be * s)) + q3 * (Real.sin (al * s) * Real.sin (be * s))

theorem dot_rot (a e b f : Fin 3 → ℝ) (al be s : ℝ) :
    dot (rot a e (al * s)) (rot b f (be * s))
      = Fgen (dot a b) (dot e b) (dot a f) (dot e f) al be s := by
  simp only [dot, rot, Fgen, Fin.sum_univ_three]
  ring

theorem Fgen_hasDeriv (q0 q1 q2 q3 al be s : ℝ) :
    HasDerivAt (fun x => Fgen q0 q1 q2 q3 al be x)
      (al * Fgen q1 (-q0) q3 (-q2) al be s + be * Fgen q2 q3 (-q0) (-q1) al be s) s := by
  have ha : HasDerivAt (fun x : ℝ => al * x) al s := by
    simpa using (hasDerivAt_id' s).const_mul al
  have hb : HasDerivAt (fun x : ℝ => be * x) be s := by
    simpa using (hasDerivAt_id' s).const_mul be
  have hca := ha.cos
  have hsa := ha.sin
  have hcb := hb.cos
  have hsb := hb.sin
  have h := ((((hca.mul hcb).const_mul q0).add ((hsa.mul hcb).const_mul q1)).add
    ((hca.mul hsb).const_mul q2)).add ((hsa.mul hsb).const_mul q3)
  unfold Fgen
  refine h.congr_deriv ?_
  first
    | ring
    | (simp only [Pi.mul_apply, Pi.add_apply]; ring)

/-- Taylor data of the pair dot product: `(A_k, B_k, C_k, D_k)`, a polynomial recursion. -/
noncomputable def coef (n1 n2 A0 B0 C0 D0 : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (A0, B0, C0, D0)
  | k + 1 =>
    ((coef n1 n2 A0 B0 C0 D0 k).2.1 + (coef n1 n2 A0 B0 C0 D0 k).2.2.1,
     -n1 * (coef n1 n2 A0 B0 C0 D0 k).1 + (coef n1 n2 A0 B0 C0 D0 k).2.2.2,
     -n2 * (coef n1 n2 A0 B0 C0 D0 k).1 + (coef n1 n2 A0 B0 C0 D0 k).2.2.2,
     -n1 * (coef n1 n2 A0 B0 C0 D0 k).2.2.1 - n2 * (coef n1 n2 A0 B0 C0 D0 k).2.1)

/-- Piece 1: the dot product of two great-circle motions and its Taylor polynomial. -/
theorem pair_dot_taylor {a e b f : Fin 3 → ℝ}
    (ha : (∑ k, (a k) ^ 2) = 1) (he : (∑ k, (e k) ^ 2) = 1) (hae : dot a e = 0)
    (hb : (∑ k, (b k) ^ 2) = 1) (hf : (∑ k, (f k) ^ 2) = 1) (hbf : dot b f = 0)
    {al be : ℝ} (hal : 0 ≤ al) (hbe : 0 ≤ be) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |dot (rot a e (al * s)) (rot b f (be * s))
        - T (fun k => (coef (al ^ 2) (be ^ 2) (dot a b) (al * dot e b) (be * dot a f)
            (al * be * dot e f) k).1) N s|
      ≤ ((al + be) * s) ^ N / (N.factorial : ℝ) := by
  -- the reversed frames `(e, -a)` and `(f, -b)` are orthonormal too
  have hna : (∑ k, ((fun k => -a k) k) ^ 2) = 1 := by
    simp only [neg_sq]
    exact ha
  have hnb : (∑ k, ((fun k => -b k) k) ^ 2) = 1 := by
    simp only [neg_sq]
    exact hb
  have hea : dot e (fun k => -a k) = 0 := by
    simp only [dot, Fin.sum_univ_three] at hae ⊢
    linarith
  have hfb : dot f (fun k => -b k) = 0 := by
    simp only [dot, Fin.sum_univ_three] at hbf ⊢
    linarith
  have keyB : ∀ x, Fgen (dot e b) (-(dot a b)) (dot e f) (-(dot a f)) al be x
      = dot (rot e (fun k => -a k) (al * x)) (rot b f (be * x)) := by
    intro x
    simp only [dot, rot, Fgen, Fin.sum_univ_three]
    ring
  have keyC : ∀ x, Fgen (dot a f) (dot e f) (-(dot a b)) (-(dot e b)) al be x
      = dot (rot a e (al * x)) (rot f (fun k => -b k) (be * x)) := by
    intro x
    simp only [dot, rot, Fgen, Fin.sum_univ_three]
    ring
  have keyD : ∀ x, Fgen (dot e f) (-(dot a f)) (-(dot e b)) (dot a b) al be x
      = dot (rot e (fun k => -a k) (al * x)) (rot f (fun k => -b k) (be * x)) := by
    intro x
    simp only [dot, rot, Fgen, Fin.sum_univ_three]
    ring
  rw [dot_rot]
  refine dot_taylor_A
    (A := fun x => Fgen (dot a b) (dot e b) (dot a f) (dot e f) al be x)
    (B := fun x => al * Fgen (dot e b) (-(dot a b)) (dot e f) (-(dot a f)) al be x)
    (C := fun x => be * Fgen (dot a f) (dot e f) (-(dot a b)) (-(dot e b)) al be x)
    (D := fun x => al * be * Fgen (dot e f) (-(dot a f)) (-(dot e b)) (dot a b) al be x)
    (cB := fun k => (coef (al ^ 2) (be ^ 2) (dot a b) (al * dot e b) (be * dot a f)
      (al * be * dot e f) k).2.1)
    (cC := fun k => (coef (al ^ 2) (be ^ 2) (dot a b) (al * dot e b) (be * dot a f)
      (al * be * dot e f) k).2.2.1)
    (cD := fun k => (coef (al ^ 2) (be ^ 2) (dot a b) (al * dot e b) (be * dot a f)
      (al * be * dot e f) k).2.2.2)
    (r := s) hal hbe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) N s ⟨hs, le_refl s⟩
  · intro x
    exact Fgen_hasDeriv _ _ _ _ al be x
  · intro x
    refine ((Fgen_hasDeriv (dot e b) (-(dot a b)) (dot e f) (-(dot a f)) al be x).const_mul
      al).congr_deriv ?_
    simp only [Fgen]
    ring
  · intro x
    refine ((Fgen_hasDeriv (dot a f) (dot e f) (-(dot a b)) (-(dot e b)) al be x).const_mul
      be).congr_deriv ?_
    simp only [Fgen]
    ring
  · intro x
    refine ((Fgen_hasDeriv (dot e f) (-(dot a f)) (-(dot e b)) (dot a b) al be x).const_mul
      (al * be)).congr_deriv ?_
    simp only [Fgen]
    ring
  · intro x
    show |Fgen (dot a b) (dot e b) (dot a f) (dot e f) al be x| ≤ 1
    rw [← dot_rot]
    exact abs_dot_le_one (rot_unit ha he hae _) (rot_unit hb hf hbf _)
  · intro x
    show |al * Fgen (dot e b) (-(dot a b)) (dot e f) (-(dot a f)) al be x| ≤ al
    rw [keyB x, abs_mul, abs_of_nonneg hal]
    have h1 := abs_dot_le_one (rot_unit he hna hea (al * x)) (rot_unit hb hf hbf (be * x))
    calc al * |dot (rot e (fun k => -a k) (al * x)) (rot b f (be * x))| ≤ al * 1 :=
          mul_le_mul_of_nonneg_left h1 hal
      _ = al := mul_one al
  · intro x
    show |be * Fgen (dot a f) (dot e f) (-(dot a b)) (-(dot e b)) al be x| ≤ be
    rw [keyC x, abs_mul, abs_of_nonneg hbe]
    have h1 := abs_dot_le_one (rot_unit ha he hae (al * x)) (rot_unit hf hnb hfb (be * x))
    calc be * |dot (rot a e (al * x)) (rot f (fun k => -b k) (be * x))| ≤ be * 1 :=
          mul_le_mul_of_nonneg_left h1 hbe
      _ = be := mul_one be
  · intro x
    show |al * be * Fgen (dot e f) (-(dot a f)) (-(dot e b)) (dot a b) al be x| ≤ al * be
    rw [keyD x, abs_mul, abs_of_nonneg (mul_nonneg hal hbe)]
    have h1 := abs_dot_le_one (rot_unit he hna hea (al * x)) (rot_unit hf hnb hfb (be * x))
    calc al * be * |dot (rot e (fun k => -a k) (al * x)) (rot f (fun k => -b k) (be * x))|
          ≤ al * be * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hal hbe)
      _ = al * be := mul_one (al * be)
  · simp [coef, Fgen]
  · simp [coef, Fgen]
  · simp [coef, Fgen]
  · simp [coef, Fgen]

/-- Piece 2: Lipschitz bound for a cubic polynomial, with explicit constant. -/
theorem cubic_lipschitz {k0 k1 k2 k3 x y X Y ε : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (hxy : |x - y| ≤ ε) :
    |(k0 + k1 * x + k2 * x ^ 2 + k3 * x ^ 3) - (k0 + k1 * y + k2 * y ^ 2 + k3 * y ^ 3)|
      ≤ ε * (|k1| + |k2| * (X + Y) + |k3| * (X ^ 2 + X * Y + Y ^ 2)) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hX : 0 ≤ X := le_trans (abs_nonneg x) hx
  have hY : 0 ≤ Y := le_trans (abs_nonneg y) hy
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) hxy
  have e : (k0 + k1 * x + k2 * x ^ 2 + k3 * x ^ 3) - (k0 + k1 * y + k2 * y ^ 2 + k3 * y ^ 3)
      = (x - y) * (k1 + k2 * (x + y) + k3 * (x ^ 2 + x * y + y ^ 2)) := by ring
  -- bounds for the two inner expressions
  have h2 : |k2 * (x + y)| ≤ |k2| * (X + Y) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx'.1, hy'.1],
      by linarith [hx'.2, hy'.2]⟩) (abs_nonneg k2)
  have hq0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have hq1 : x ^ 2 + x * y + y ^ 2 ≤ X ^ 2 + X * Y + Y ^ 2 := by
    have px : (0 : ℝ) ≤ X + x := by linarith [hx'.1]
    have py : (0 : ℝ) ≤ Y + y := by linarith [hy'.1]
    nlinarith [mul_nonneg (sub_nonneg.2 hx'.2) px, mul_nonneg (sub_nonneg.2 hy'.2) py,
      mul_nonneg (sub_nonneg.2 hx'.2) py, mul_nonneg px (sub_nonneg.2 hy'.2)]
  have h3 : |k3 * (x ^ 2 + x * y + y ^ 2)| ≤ |k3| * (X ^ 2 + X * Y + Y ^ 2) := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left hq1 (abs_nonneg k3)
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have hF : |k1 + k2 * (x + y) + k3 * (x ^ 2 + x * y + y ^ 2)|
      ≤ |k1| + |k2| * (X + Y) + |k3| * (X ^ 2 + X * Y + Y ^ 2) :=
    abs_le.mpr ⟨by linarith [neg_abs_le k1, h2'.1, h3'.1], by linarith [le_abs_self k1, h2'.2, h3'.2]⟩
  rw [e, abs_mul]
  exact mul_le_mul hxy hF (abs_nonneg _) hε

end PairDot

#print axioms PairDot.pair_dot_taylor
#print axioms PairDot.cubic_lipschitz
