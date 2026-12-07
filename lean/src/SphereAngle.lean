import Mathlib
import EnergySymmetry

/-!
# Chord distance and angle on the unit sphere

For unit vectors `a`, `b` with `a · b = cos β`, the squared chord distance is
`2 - 2 cos β ≤ β²`.  So a bound on the geodesic angle is a bound on the
Euclidean distance.  This is the conversion between a product-geodesic chart
(each point moves along a great circle by an angle `β_i`, radius
`ρ = √(Σ β_i²)`) and pointwise Euclidean closeness.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace Thomson

theorem sqDistance_eq_of_unit (a b : Fin 3 → ℝ) (ha : (∑ k : Fin 3, (a k) ^ 2) = 1)
    (hb : (∑ k : Fin 3, (b k) ^ 2) = 1) :
    sqDistance a b = 2 - 2 * ∑ k : Fin 3, a k * b k := by
  simp only [sqDistance, Fin.sum_univ_three] at ha hb ⊢
  linear_combination ha + hb

/-- Chord distance is at most the angle. -/
theorem sqDistance_le_angle_sq (a b : Fin 3 → ℝ) (ha : (∑ k : Fin 3, (a k) ^ 2) = 1)
    (hb : (∑ k : Fin 3, (b k) ^ 2) = 1) (β : ℝ)
    (h : (∑ k : Fin 3, a k * b k) = Real.cos β) : sqDistance a b ≤ β ^ 2 := by
  rw [sqDistance_eq_of_unit a b ha hb, h]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
  linarith

/-- If the angles `β_i` between corresponding points satisfy `Σ β_i² ≤ ρ²` (`ρ ≥ 0`),
then every point is within Euclidean distance `ρ` of its partner. -/
theorem pointwise_of_geodesic {n : ℕ} (q r : Configuration n) (hq : OnUnitSphere q)
    (hr : OnUnitSphere r) (β : Fin n → ℝ) (ρ : ℝ)
    (hdot : ∀ i, (∑ k : Fin 3, q i k * r i k) = Real.cos (β i))
    (hsum : ∑ i : Fin n, (β i) ^ 2 ≤ ρ ^ 2) (i : Fin n) :
    sqDistance (q i) (r i) ≤ ρ ^ 2 := by
  have hβ : (β i) ^ 2 ≤ ρ ^ 2 :=
    le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (β j)) (Finset.mem_univ i)) hsum
  exact le_trans (sqDistance_le_angle_sq (q i) (r i) (hq i) (hr i) (β i) (hdot i)) hβ

end Thomson

#print axioms Thomson.sqDistance_le_angle_sq
#print axioms Thomson.pointwise_of_geodesic
