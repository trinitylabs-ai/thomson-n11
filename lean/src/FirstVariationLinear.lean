import Mathlib
import SphereStationarity
import MinimizerStationary

/-!
# Linearity of the first variation and rotation invariance

`ThomsonStationarity.forceFirstVariation p v` is linear in the velocity `v`,
and it vanishes on every infinitesimal rotation of the configuration.  Hence a
configuration is stationary as soon as every tangent velocity is the sum of a
velocity with vanishing first variation and an infinitesimal rotation.

Generic in the number of points.  No numerical certificate is used.
Written by Claude (advisory).  No `sorry` or new `axiom` occurs in this file.
-/

namespace Thomson
open ThomsonStationarity
open scoped Matrix

theorem forceFirstVariation_add {n : ℕ} (p v w : Configuration n) :
    forceFirstVariation p (v + w) = forceFirstVariation p v + forceFirstVariation p w := by
  unfold forceFirstVariation
  have h : (∑ i : Fin n, ∑ k : Fin 3, force p i k * (v + w) i k)
      = (∑ i : Fin n, ∑ k : Fin 3, force p i k * v i k)
        + ∑ i : Fin n, ∑ k : Fin 3, force p i k * w i k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.add_apply]
    ring
  rw [h]
  ring

theorem forceFirstVariation_smul {n : ℕ} (p v : Configuration n) (c : ℝ) :
    forceFirstVariation p (c • v) = c * forceFirstVariation p v := by
  unfold forceFirstVariation
  have h : (∑ i : Fin n, ∑ k : Fin 3, force p i k * (c • v) i k)
      = c * ∑ i : Fin n, ∑ k : Fin 3, force p i k * v i k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  ring

/-- Infinitesimal rotation of a configuration about the axis `ω`. -/
def rotationField {n : ℕ} (ω : Fin 3 → ℝ) (p : Configuration n) : Configuration n :=
  fun i => ω ⨯₃ p i

/-- The energy is rotation invariant to first order, at every configuration. -/
theorem forceFirstVariation_rotationField {n : ℕ} (p : Configuration n) (ω : Fin 3 → ℝ) :
    forceFirstVariation p (rotationField ω p) = 0 := by
  rw [force_pair_first_variation, pair_first_variation_order]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs
  · have h : (∑ k : Fin 3,
        (p i k - p j k) * (rotationField ω p i k - rotationField ω p j k)) = 0 := by
      norm_num [rotationField, cross_apply, Fin.sum_univ_succ, Matrix.cons_val_two] <;> ring
    rw [h]
    simp
  · rfl

/-- If every tangent velocity splits into a velocity with vanishing first
variation plus an infinitesimal rotation, the configuration is stationary. -/
theorem stationary_of_split {n : ℕ} (p : Configuration n)
    (hsplit : ∀ v : Configuration n, TangentVelocities p v →
      ∃ (c : Configuration n) (ω : Fin 3 → ℝ),
        forceFirstVariation p c = 0 ∧ v = c + rotationField ω p) :
    Stationary p := by
  intro v hv
  obtain ⟨c, ω, hc, hvdec⟩ := hsplit v hv
  rw [hvdec, forceFirstVariation_add, hc, forceFirstVariation_rotationField, add_zero]

end Thomson

#print axioms Thomson.forceFirstVariation_rotationField
#print axioms Thomson.stationary_of_split
