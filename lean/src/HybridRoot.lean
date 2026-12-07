import EnergyMinimizerExists
import MinimizerStationary
import Mathlib.Tactic

/-! Checked analytic rules for the external exact N=11 route.
The last theorem exposes the remaining physical hypotheses as arguments.
There are no declarations of certificate truth in this module. -/
namespace Thomson.HybridRoot

/-- `upperSq` bounds the squared physical chord from above.
The interval checker proves `upperSq*q² ≤ 1` on its registered region. -/
theorem pair_of_square {s upperSq q : ℝ} (hs : 0 < s) (hu : s ≤ upperSq)
    (hcheck : upperSq * q ^ 2 ≤ 1) : q ≤ 1 / Real.sqrt s := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  have h : s * q ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right hu (sq_nonneg q)).trans hcheck
  apply (le_div_iff₀ hr).2
  have h' : (q * Real.sqrt s) ^ 2 ≤ 1 := by
    rw [mul_pow, hsq, mul_comm]
    exact h
  nlinarith [sq_nonneg (q * Real.sqrt s - 1)]

/-- Pair certificates once per unordered pair, with the original definition of Coulomb energy. -/
theorem energy_of_pair_rows (P : Configuration 11) (q upperSq : Fin 11 → Fin 11 → ℝ)
    (h : ∀ i j, i < j → 0 < sqDistance (P i) (P j) ∧
          sqDistance (P i) (P j) ≤ upperSq i j ∧ upperSq i j * (q i j) ^ 2 ≤ 1) :
    (∑ i, ∑ j, if i < j then q i j else 0) ≤ energy P := by
  unfold energy
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  by_cases hlt : i < j
  · simp only [if_pos hlt]
    obtain ⟨hs, hu, hc⟩ := h i j hlt
    exact pair_of_square hs hu hc
  · simp [hlt]

/-- A rowwise coefficient comparison with a one-sided debit.
The signs can be discharged separately from the matrix identity. -/
theorem signed_budget {ι : Type*} [Fintype ι] (w E A G D : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (assembly : ∀ i, G i - A i ≤ E i)
    (sign : ∀ i, E i ≤ D i) :
    ∑ i, w i * (G i - D i) ≤ ∑ i, w i * A i := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  linarith [assembly i, sign i]

/-- The external computation uses native controls; each normalized DRS price is one third of a native price. -/
theorem stationary_leaf_exclusion (en U τ r b : ℝ) (hr : 0 < r)
    (hτ : 0 ≤ τ) (hb : 0 < b) (h : 3 * b ≤ (en - U - τ) / r^2) :
    U < en := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hm := (le_div_iff₀ hr2).mp h
  have hp : 0 < 3 * b * r^2 := by positivity
  linarith

/-- The shortlist must cover every competitive stationary configuration in the exterior,
including degenerate boundary cases. Zero-violation solver logs alone do not supply this. -/
theorem global_of_root_and_graphs (root : Configuration 11) (U : ℝ)
    (Inside Cap : Configuration 11 → Prop)
    (graphCell : Fin 17 → Configuration 11 → Prop)
    (hroot : OnUnitSphere root) (hnc : NoCollisions root) (hub : energy root ≤ U)
    (hcap : ∀ p : Configuration 11, OnUnitSphere p → NoCollisions p → Stationary p →
        energy p ≤ U → Cap p)
    (hcover : ∀ p : Configuration 11, OnUnitSphere p → NoCollisions p → Stationary p →
        Cap p → energy p ≤ U → Inside p ∨ ∃ i, graphCell i p)
    (hinner : ∀ p : Configuration 11, OnUnitSphere p → NoCollisions p → Stationary p →
        Cap p → Inside p → energy p ≤ U → energy root ≤ energy p)
    (houter : ∀ i (p : Configuration 11), OnUnitSphere p → NoCollisions p → Stationary p →
        Cap p → ¬ Inside p → graphCell i p → energy p ≤ U → False) :
    IsGlobalMinimum root := by
  refine ⟨hroot, hnc, ?_⟩
  obtain ⟨p, hs, hc, hmin⟩ := exists_admissible_minimizer root hroot hnc
  have st := minimizer_stationary p hs hc hmin
  have eu := (hmin root hroot hnc).trans hub
  have cap := hcap p hs hc st eu
  have inside : Inside p := by
    by_contra hout
    rcases hcover p hs hc st cap eu with hin | ⟨i, hg⟩
    · exact hout hin
    · exact houter i p hs hc st cap hout hg eu
  intro q qs qc
  exact (hinner p hs hc st cap inside eu).trans (hmin q qs qc)

#print axioms pair_of_square
#print axioms energy_of_pair_rows
#print axioms signed_budget
#print axioms stationary_leaf_exclusion
#print axioms global_of_root_and_graphs
end Thomson.HybridRoot
