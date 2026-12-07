import GlobalGeometry

/-!
# Tangent-line lower bound for the Coulomb pair kernel ("energy support")

For unit vectors the pair energy is `1 / sqrt (2 - 2 t)` with `t` the dot
product.  This kernel is convex in `t`, so it lies above each of its tangent
lines.  Summing over pairs gives a lower bound of the energy that is linear in
the pair dots, for ANY choice of reference dots `t0 i j < 1`.

No numerical certificate is used.  Written by Claude (advisory); not yet
compiled when first added.  No `sorry` or new `axiom` occurs in this file.
-/

namespace Thomson

/-- `1 / y` lies above its tangent line at `y0`, written with `a = (y0² - y²) / 2`. -/
theorem inv_ge_tangent {y y0 a : ℝ} (hy : 0 < y) (hy0 : 0 < y0)
    (ha : a = (y0 ^ 2 - y ^ 2) / 2) :
    1 / y0 + a / y0 ^ 3 ≤ 1 / y := by
  have hy' : y ≠ 0 := ne_of_gt hy
  have hy0' : y0 ≠ 0 := ne_of_gt hy0
  have hy03 : y0 ^ 3 ≠ 0 := pow_ne_zero 3 hy0'
  rw [← sub_nonneg, div_add_div _ _ hy0' hy03, div_sub_div _ _ hy' (mul_ne_zero hy0' hy03)]
  apply div_nonneg
  · subst ha
    nlinarith [mul_nonneg hy0.le
      (mul_nonneg (sq_nonneg (y - y0)) (by linarith : (0 : ℝ) ≤ y + 2 * y0))]
  · exact mul_nonneg hy.le (mul_nonneg hy0.le (pow_nonneg hy0.le 3))

/-- The kernel `t ↦ 1 / sqrt (2 - 2 t)` lies above its tangent line at `t0`. -/
theorem kernel_ge_tangent {t t0 : ℝ} (ht : t < 1) (ht0 : t0 < 1) :
    1 / Real.sqrt (2 - 2 * t0) + (t - t0) / Real.sqrt (2 - 2 * t0) ^ 3
      ≤ 1 / Real.sqrt (2 - 2 * t) := by
  have hy : 0 < Real.sqrt (2 - 2 * t) := Real.sqrt_pos.2 (by linarith)
  have hy0 : 0 < Real.sqrt (2 - 2 * t0) := Real.sqrt_pos.2 (by linarith)
  have hy2 : Real.sqrt (2 - 2 * t) ^ 2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have hy02 : Real.sqrt (2 - 2 * t0) ^ 2 = 2 - 2 * t0 := Real.sq_sqrt (by linarith)
  apply inv_ge_tangent hy hy0
  rw [hy2, hy02]
  ring

/-- Pair version for two distinct points of the unit sphere. -/
theorem pair_energy_ge_tangent {a b : Fin 3 → ℝ}
    (ha : (∑ k, (a k) ^ 2) = 1) (hb : (∑ k, (b k) ^ 2) = 1) (hne : a ≠ b)
    {t0 : ℝ} (ht0 : t0 < 1) :
    1 / Real.sqrt (2 - 2 * t0) + (dot a b - t0) / Real.sqrt (2 - 2 * t0) ^ 3
      ≤ 1 / Real.sqrt (sqDistance a b) := by
  rw [sqDistance_eq_two_sub_dot ha hb]
  exact kernel_ge_tangent (dot_lt_one ha hb hne) ht0

/-- Energy support: for any reference dots below `1`, the energy of an
admissible configuration is at least the sum of the tangent lines evaluated at
its actual pair dots. -/
theorem energy_ge_support {n : ℕ} (p : Configuration n)
    (hs : OnUnitSphere p) (hc : NoCollisions p)
    (t0 : Fin n → Fin n → ℝ) (ht0 : ∀ i j : Fin n, t0 i j < 1) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          (1 / Real.sqrt (2 - 2 * t0 i j)
            + (dot (p i) (p j) - t0 i j) / Real.sqrt (2 - 2 * t0 i j) ^ 3)
        else 0)
      ≤ energy p := by
  unfold energy
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hij
  · exact pair_energy_ge_tangent (hs i) (hs j) (hc i j (ne_of_lt hij)) (ht0 i j)
  · exact le_refl 0

end Thomson

#print axioms Thomson.kernel_ge_tangent
#print axioms Thomson.energy_ge_support
