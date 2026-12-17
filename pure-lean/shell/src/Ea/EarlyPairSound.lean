import EarlyPairData
import GlobalGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reuse the algebra of formal_sources/PairCubicMinorant.lean with a
small import set and no linkage to any external receipt. The polynomial
argument x is the SQUARED chord, the contacts s1, s2 are chord LENGTHS.
The formula agrees with cub() in saddle5_active/pairs.py. -/

namespace Thomson.EarlyPair
noncomputable section

/-- Coefficients of the positive cubic factor, written with `e1 = s1 + s2`, `e2 = s1 * s2`. -/
def cubR0 (e1 e2 : ℝ) : ℝ := 2 * e1 ^ 3 * e2
def cubR1 (e1 e2 : ℝ) : ℝ := e1 ^ 2 * e2 + (e1 ^ 2 + e2) ^ 2
def cubR2 (e1 e2 : ℝ) : ℝ := 2 * e1 * (e1 ^ 2 + e2)
def cubR3 (e1 e2 : ℝ) : ℝ := e1 ^ 2 + e2

/-- Numerators of the minorant's coefficients in powers of `x = s²`. -/
def cubA0 (e1 e2 : ℝ) : ℝ := 2 * e1 * e2 * cubR0 e1 e2 - e2 ^ 2 * cubR1 e1 e2
def cubA1 (e1 e2 : ℝ) : ℝ :=
  2 * e1 * cubR0 e1 e2 - (e1 ^ 2 + 2 * e2) * cubR1 e1 e2 + 2 * e1 * e2 * cubR2 e1 e2
    - e2 ^ 2 * cubR3 e1 e2
def cubA2 (e1 e2 : ℝ) : ℝ :=
  -cubR1 e1 e2 + 2 * e1 * cubR2 e1 e2 - (e1 ^ 2 + 2 * e2) * cubR3 e1 e2
def cubA3 (e1 e2 : ℝ) : ℝ := -cubR3 e1 e2

/-- The key identity.  No hypotheses. -/
theorem cubic_identity (e1 e2 s : ℝ) :
    2 * e1 ^ 3 * e2 ^ 3
        - s * (cubA0 e1 e2 + cubA1 e1 e2 * s ^ 2 + cubA2 e1 e2 * s ^ 4 + cubA3 e1 e2 * s ^ 6)
      = (s ^ 2 - e1 * s + e2) ^ 2
          * (cubR3 e1 e2 * s ^ 3 + cubR2 e1 e2 * s ^ 2 + cubR1 e1 e2 * s + cubR0 e1 e2) := by
  unfold cubA0 cubA1 cubA2 cubA3 cubR0 cubR1 cubR2 cubR3
  ring

/-- The minorant as a cubic in `x = s² = 2 - 2 t`. -/
noncomputable def cubicInX (s1 s2 x : ℝ) : ℝ :=
  (cubA0 (s1 + s2) (s1 * s2) + cubA1 (s1 + s2) (s1 * s2) * x
      + cubA2 (s1 + s2) (s1 * s2) * x ^ 2 + cubA3 (s1 + s2) (s1 * s2) * x ^ 3)
    / (2 * (s1 + s2) ^ 3 * (s1 * s2) ^ 3)


/-- The minorant gap after clearing its positive denominator. -/
theorem factor (a b s : ℝ) :
    2 * (a+b)^3 * (a*b)^3 -
        s * (cubA0 (a+b) (a*b) + cubA1 (a+b) (a*b) * (s^2)
          + cubA2 (a+b) (a*b) * (s^2)^2 + cubA3 (a+b) (a*b) * (s^2)^3)
      = ((s-a)*(s-b))^2 *
          (cubR3 (a+b) (a*b) * s^3 + cubR2 (a+b) (a*b) * s^2
            + cubR1 (a+b) (a*b) * s + cubR0 (a+b) (a*b)) := by
  rw [show (s^2)^2 = s^4 by ring, show (s^2)^3 = s^6 by ring,
    cubic_identity, show s^2-(a+b)*s+a*b = (s-a)*(s-b) by ring]

theorem inv_ge_cubic {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    cubicInX a b (s ^ 2) ≤ 1 / s := by
  have hd : 0 < 2 * (a+b)^3 * (a*b)^3 := by positivity
  unfold cubicInX
  rw [div_le_div_iff₀ hd hs, one_mul, mul_comm _ s, ← sub_nonneg, factor]
  apply mul_nonneg (sq_nonneg _)
  unfold cubR3 cubR2 cubR1 cubR0
  positivity

theorem contact_iff {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    cubicInX a b (s ^ 2) = 1 / s ↔ s = a ∨ s = b := by
  have hd : 0 < 2 * (a+b)^3 * (a*b)^3 := by positivity
  have hr : 0 < cubR3 (a+b) (a*b) * s^3 + cubR2 (a+b) (a*b) * s^2
            + cubR1 (a+b) (a*b) * s + cubR0 (a+b) (a*b) := by
    unfold cubR3 cubR2 cubR1 cubR0
    positivity
  unfold cubicInX
  rw [div_eq_div_iff hd.ne' hs.ne', one_mul, mul_comm _ s, eq_comm,
    ← sub_eq_zero, factor, mul_eq_zero, or_iff_left hr.ne', sq_eq_zero_iff,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The minorant as a function of the dot product `t`: a cubic polynomial in `t`. -/
noncomputable def pairCubic (s1 s2 t : ℝ) : ℝ := cubicInX s1 s2 (2 - 2 * t)


def s1 (i j : Fin 11) : ℝ := ((row i j).2.1 : ℝ) / D
def s2 (i j : Fin 11) : ℝ := ((row i j).2.2 : ℝ) / D
def K (i j : Fin 11) (x : ℝ) := cubicInX (s1 i j) (s2 i j) x

theorem s1_pos (i j : Fin 11) : 0 < s1 i j :=
  div_pos (Nat.cast_pos.mpr (all_contacts.2.2 i j).1)
    (Nat.cast_pos.mpr all_contacts.2.1)
theorem s2_pos (i j : Fin 11) : 0 < s2 i j :=
  div_pos (Nat.cast_pos.mpr (all_contacts.2.2 i j).2.1)
    (Nat.cast_pos.mpr all_contacts.2.1)

theorem for_chord (i j : Fin 11) {s : ℝ} (hs : 0 < s) :
    K i j (s ^ 2) ≤ 1 / s :=
  inv_ge_cubic (s1_pos i j) (s2_pos i j) hs

theorem at_contacts (i j : Fin 11) {s : ℝ} (hs : 0 < s) :
    K i j (s ^ 2) = 1 / s ↔ s = s1 i j ∨ s = s2 i j :=
  contact_iff (s1_pos i j) (s2_pos i j) hs

theorem for_dots (i j : Fin 11) {t : ℝ} (ht : t < 1) :
    pairCubic (s1 i j) (s2 i j) t ≤ 1 / Real.sqrt (2 - 2 * t) := by
  have hx : 0 < 2 - 2 * t := by linarith
  have h := for_chord i j (Real.sqrt_pos.mpr hx)
  rw [Real.sq_sqrt hx.le] at h
  exact h

theorem for_points (i j : Fin 11) {a b : Fin 3 → ℝ}
    (ha : (∑ k, (a k)^2) = 1) (hb : (∑ k, (b k)^2) = 1) (hne : a ≠ b) :
    pairCubic (s1 i j) (s2 i j) (dot a b) ≤ 1 / Real.sqrt (sqDistance a b) := by
  rw [sqDistance_eq_two_sub_dot ha hb]
  exact for_dots i j (dot_lt_one ha hb hne)

/-- Any physical placement, not only the early shell. -/
theorem for_energy (p : Configuration 11) (hs : OnUnitSphere p) (hc : NoCollisions p) :
    (∑ i : Fin 11, ∑ j : Fin 11,
        if i < j then pairCubic (s1 i j) (s2 i j) (dot (p i) (p j)) else 0)
      ≤ energy p := by
  unfold energy
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hij
  · exact for_points i j (hs i) (hs j) (hc i j (ne_of_lt hij))
  · exact le_refl 0

end
end Thomson.EarlyPair

#print axioms Thomson.EarlyPair.for_chord
#print axioms Thomson.EarlyPair.at_contacts
#print axioms Thomson.EarlyPair.for_energy
