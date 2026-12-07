import Mathlib
import GlobalGeometry
import SphereStationarity

/-!
# A minimiser of the Coulomb energy is stationary

`Stationary p` says that the first variation of the energy vanishes for every
velocity that is tangent to the product of spheres at `p`.  If `p` minimises
the energy among admissible configurations, then `p` is stationary.

The proof moves `p` along the normalised straight line `p + x v` and uses the
generic derivative formula `ThomsonStationarity.energy_hasDeriv` (valid for
every number of points) together with Fermat's rule.

This discharges OBLIGATION 2 of `N11ShellBridge.lean` for the actual energy.
No numerical certificate is used.  Written by Claude (advisory); not yet
compiled when first added.  No `sorry` or new `axiom` occurs in this file.
-/

namespace Thomson
open ThomsonStationarity

/-- Vanishing first variation for all tangent velocities. -/
def Stationary {n : ℕ} (p : Configuration n) : Prop :=
  ∀ v : Configuration n, TangentVelocities p v → forceFirstVariation p v = 0

/-- The normalised straight-line variation of `p` with velocity `v`. -/
noncomputable def variation {n : ℕ} (p v : Configuration n) (x : ℝ) : Configuration n :=
  fun i k => (p i k + x * v i k) / Real.sqrt (1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2)

theorem variation_zero {n : ℕ} (p v : Configuration n) : variation p v 0 = p := by
  funext i k
  simp [variation]

theorem variation_onUnitSphere {n : ℕ} (p v : Configuration n) (hs : OnUnitSphere p)
    (hv : TangentVelocities p v) (x : ℝ) : OnUnitSphere (variation p v x) := by
  intro i
  have hc : 0 ≤ ∑ k' : Fin 3, (v i k') ^ 2 := Finset.sum_nonneg (fun k' _ => sq_nonneg _)
  have hD : 0 < 1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2 := by
    have := mul_nonneg (sq_nonneg x) hc
    linarith
  have hsq : Real.sqrt (1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2) ^ 2
      = 1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2 := Real.sq_sqrt hD.le
  have hs' : (∑ k : Fin 3, (p i k) ^ 2) = 1 := hs i
  have ht' : (∑ k : Fin 3, p i k * v i k) = 0 := hv i
  simp only [variation, div_pow]
  rw [← Finset.sum_div, hsq, div_eq_one_iff_eq hD.ne']
  simp only [Fin.sum_univ_three] at hs' ht' ⊢
  linear_combination hs' + 2 * x * ht'

theorem variation_hasDerivAt {n : ℕ} (p v : Configuration n) (i : Fin n) (k : Fin 3) :
    HasDerivAt (fun x : ℝ => variation p v x i k) (v i k) 0 := by
  unfold variation
  have hnum : HasDerivAt (fun x : ℝ => p i k + x * v i k) (v i k) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (v i k)).const_add (p i k)
    simpa using h
  have hin : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2) 0 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
      (∑ k' : Fin 3, (v i k') ^ 2)).const_add 1
    simpa using h
  have hden : HasDerivAt
      (fun x : ℝ => Real.sqrt (1 + x ^ 2 * ∑ k' : Fin 3, (v i k') ^ 2)) 0 0 := by
    have h := hin.sqrt (by norm_num)
    simpa using h
  have hq := hnum.div hden (by norm_num)
  convert hq using 1
  simp

/-- OBLIGATION 2 for the actual energy: a minimiser among admissible
configurations is stationary. -/
theorem minimizer_stationary {n : ℕ} (p : Configuration n) (hs : OnUnitSphere p)
    (hc : NoCollisions p)
    (hmin : ∀ q : Configuration n, OnUnitSphere q → NoCollisions q → energy p ≤ energy q) :
    Stationary p := by
  intro v hv
  have hp : ∀ i k, HasDerivAt (fun x : ℝ => variation p v x i k) (v i k) 0 :=
    fun i k => variation_hasDerivAt p v i k
  have h0 : variation p v 0 = p := variation_zero p v
  have hpos0 : ∀ i j, i ≠ j →
      0 < sqDistance (variation p v 0 i) (variation p v 0 j) := by
    intro i j hij
    rw [h0]
    exact sqDistance_pos (hc i j hij)
  have hderiv := energy_hasDeriv (variation p v) v 0 hp hpos0
  have hev : ∀ᶠ x in nhds (0 : ℝ), ∀ i j : Fin n, i ≠ j →
      0 < sqDistance (variation p v x i) (variation p v x j) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun x h => absurd hij h)
    · have hcont : ContinuousAt
          (fun x : ℝ => sqDistance (variation p v x i) (variation p v x j)) 0 :=
        (sqDistance_hasDeriv (variation p v) v 0 hp i j).continuousAt
      have hlt := hcont.tendsto.eventually (lt_mem_nhds (hpos0 i j hij))
      exact hlt.mono (fun x hx _ => hx)
  have hloc : IsLocalMin (fun x : ℝ => energy (variation p v x)) 0 := by
    have hle : ∀ᶠ x in nhds (0 : ℝ),
        energy (variation p v 0) ≤ energy (variation p v x) := by
      apply hev.mono
      intro x hx
      rw [h0]
      apply hmin
      · exact variation_onUnitSphere p v hs hv x
      · intro i j hij heq
        have h := hx i j hij
        rw [heq] at h
        have hz : sqDistance (variation p v x j) (variation p v x j) = 0 := by
          simp [sqDistance]
        linarith
    exact hle
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  rw [h0] at hzero
  exact hzero

end Thomson

#print axioms Thomson.minimizer_stationary
