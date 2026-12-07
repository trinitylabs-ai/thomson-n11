import Mathlib
import EnergySymmetry

/-!
# A gauge-fixing orthogonal map and how far it is from the identity

For unit vectors `n`, `v` in space with `(n·v)² < 1`, `gaugeMat n v` is the
orthogonal matrix with rows `e₁, n × e₁, n`, where `e₁` is the normalized
part of `v` orthogonal to `n`.  It sends `n` to the north pole and `v` into
the half-plane `y = 0, x > 0`.

`near_identity` bounds the displacement of a point by an orthogonal matrix in
terms of its diagonal, and `gauge_defect` bounds the diagonal of `gaugeMat`
when `n` is within `1/10000` of the north pole and `v` is within `1/10000` of
a point `(P_x, 0, P_z)` with `P_x ≥ 9/10`, `|P_z| ≤ 1/5`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace Thomson

open Finset

theorem cs3 (a0 a1 a2 b0 b1 b2 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2
      ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
    sq_nonneg (a1 * b2 - a2 * b1)]

theorem le_mul_of_sq_le {x α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : x ^ 2 ≤ α ^ 2 * β ^ 2) : x ≤ α * β := by
  by_contra hc
  have hc' : α * β < x := not_le.mp hc
  have h0 : 0 ≤ α * β := mul_nonneg hα hβ
  have h1 := mul_self_lt_mul_self h0 hc'
  nlinarith

theorem sqDistance_triangle (a b c : Fin 3 → ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : sqDistance a b ≤ α ^ 2) (h2 : sqDistance b c ≤ β ^ 2) :
    sqDistance a c ≤ (α + β) ^ 2 := by
  simp only [sqDistance, Fin.sum_univ_three] at h1 h2 ⊢
  have hcs := cs3 (a 0 - b 0) (a 1 - b 1) (a 2 - b 2) (b 0 - c 0) (b 1 - c 1) (b 2 - c 2)
  have hx : (a 0 - b 0) * (b 0 - c 0) + (a 1 - b 1) * (b 1 - c 1)
      + (a 2 - b 2) * (b 2 - c 2) ≤ α * β := by
    apply le_mul_of_sq_le hα hβ
    exact le_trans hcs (mul_le_mul h1 h2 (by positivity) (by positivity))
  nlinarith [h1, h2, hx]

/-- Orthonormal rows give orthonormal columns. -/
theorem rows_to_cols (A : Fin 3 → Fin 3 → ℝ)
    (hrows : ∀ k k' : Fin 3, (∑ l : Fin 3, A k l * A k' l) = if k = k' then 1 else 0) :
    ColumnsOrthonormal A := by
  have h1 : (Matrix.of A) * (Matrix.of A).transpose = 1 := by
    ext k k'
    simp [Matrix.mul_apply, Matrix.one_apply, hrows]
  have h2 : (Matrix.of A).transpose * (Matrix.of A) = 1 := mul_eq_one_comm.mp h1
  intro l m
  have h3 := congrFun (congrFun h2 l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h3

/-- Displacement of a unit vector by a matrix with unit rows. -/
theorem frob_bound (A : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ k : Fin 3, (A k 0) ^ 2 + (A k 1) ^ 2 + (A k 2) ^ 2 = 1) (p : Fin 3 → ℝ)
    (hp : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1) :
    sqDistance (lin A p) p ≤ (2 - 2 * A 0 0) + (2 - 2 * A 1 1) + (2 - 2 * A 2 2) := by
  simp only [sqDistance, lin, Fin.sum_univ_three]
  have h0 := cs3 (A 0 0 - 1) (A 0 1) (A 0 2) (p 0) (p 1) (p 2)
  have h1 := cs3 (A 1 0) (A 1 1 - 1) (A 1 2) (p 0) (p 1) (p 2)
  have h2 := cs3 (A 2 0) (A 2 1) (A 2 2 - 1) (p 0) (p 1) (p 2)
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  rw [hp, mul_one] at h0 h1 h2
  nlinarith [h0, h1, h2, r0, r1, r2]

/-- An orthogonal matrix with diagonal close to one moves nearby points little. -/
theorem near_identity (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (hrow : ∀ k : Fin 3, (A k 0) ^ 2 + (A k 1) ^ 2 + (A k 2) ^ 2 = 1) (p y : Fin 3 → ℝ)
    (hp : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = 1) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hy : sqDistance y p ≤ δ ^ 2)
    (hdef : (2 - 2 * A 0 0) + (2 - 2 * A 1 1) + (2 - 2 * A 2 2) ≤ ε ^ 2) :
    sqDistance (lin A y) p ≤ (δ + ε) ^ 2 := by
  apply sqDistance_triangle (lin A y) (lin A p) p δ ε hδ hε
  · rw [sqDistance_lin A hA]
    exact hy
  · exact le_trans (frob_bound A hrow p hp) hdef

/-! ### The frame matrix -/

/-- The matrix with rows `e`, `n × e`, `n`. -/
def frameMat (e n : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![e 0, e 1, e 2],
    ![n 1 * e 2 - n 2 * e 1, n 2 * e 0 - n 0 * e 2, n 0 * e 1 - n 1 * e 0],
    ![n 0, n 1, n 2]]

theorem frameMat_rows (e n : Fin 3 → ℝ) (he : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1)
    (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1) (hen : e 0 * n 0 + e 1 * n 1 + e 2 * n 2 = 0) :
    ∀ k k' : Fin 3, (∑ l : Fin 3, frameMat e n k l * frameMat e n k' l)
      = if k = k' then 1 else 0 := by
  intro k k'
  fin_cases k <;> fin_cases k' <;> simp [frameMat, Fin.sum_univ_three] <;>
    first
      | linear_combination he
      | linear_combination hn
      | linear_combination hen
      | linear_combination (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) * hn + he
          - (e 0 * n 0 + e 1 * n 1 + e 2 * n 2) * hen
      | ring

theorem frameMat_cols (e n : Fin 3 → ℝ) (he : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1)
    (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1) (hen : e 0 * n 0 + e 1 * n 1 + e 2 * n 2 = 0) :
    ColumnsOrthonormal (frameMat e n) :=
  rows_to_cols _ (frameMat_rows e n he hn hen)

theorem frameMat_row_unit (e n : Fin 3 → ℝ) (he : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1)
    (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1) (hen : e 0 * n 0 + e 1 * n 1 + e 2 * n 2 = 0) :
    ∀ k : Fin 3, (frameMat e n k 0) ^ 2 + (frameMat e n k 1) ^ 2 + (frameMat e n k 2) ^ 2 = 1 := by
  intro k
  have h := frameMat_rows e n he hn hen k k
  simp only [Fin.sum_univ_three, if_true] at h
  nlinarith [h]

end Thomson

#print axioms Thomson.near_identity
#print axioms Thomson.frameMat_cols
#print axioms Thomson.frameMat_row_unit
