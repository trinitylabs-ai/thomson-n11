import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic reduction from a second-derivative lower bound

This proves the scalar Taylor step used along a chart segment. It does not
assume a minimum, and it does not assert that any concrete chart derivatives
or numerical interval certificates have already been formalized.
-/

namespace Thomson

theorem scalar_taylor_lower_bound (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) t)
    (hzero : deriv f 0 = 0)
    (hsecond : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a ≤ deriv (deriv f) t) :
    f 0 + a / 2 ≤ f 1 := by
  let g : ℝ → ℝ := fun t => f t - a / 2 * t ^ 2
  let g' : ℝ → ℝ := fun t => deriv f t - a * t
  let g'' : ℝ → ℝ := fun t => deriv (deriv f) t - a
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    convert (hf t ht).hasDerivAt.sub (((hasDerivAt_id t).pow 2).const_mul (a / 2)) using 1 <;>
      dsimp [g, g'] <;> ring
  have hderiv' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    simpa [g', g''] using (hf' t ht).hasDerivAt.sub ((hasDerivAt_id t).const_mul a)
  have hconvex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (f' := g') (f'' := g'')
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv' t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      dsimp [g'']
      exact sub_nonneg.mpr (hsecond t ht)
  have hs := hconvex.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
    (hderiv 0 (by norm_num))
  have hfinal : (0 : ℝ) ≤ f 1 - a / 2 - f 0 := by
    simpa [g, g', hzero, slope_def_field] using hs
  linarith

end Thomson

#print axioms Thomson.scalar_taylor_lower_bound
