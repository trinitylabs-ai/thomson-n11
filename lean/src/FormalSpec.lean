import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-!
# Generic Thomson formalization *specification*

These are DEFINITIONS and TARGET PROPOSITIONS, not established theorems.
No global optimality statement in this file has been proved.
Compile in a Mathlib-enabled Lean 4 project before relying on it.
-/

namespace Thomson

abbrev Configuration (n : ℕ) := Fin n → Fin 3 → ℝ

def sqDistance (p q : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, (p k - q k) ^ 2

def OnUnitSphere {n : ℕ} (p : Configuration n) : Prop :=
  ∀ i : Fin n, (∑ k : Fin 3, (p i k) ^ 2) = 1

def NoCollisions {n : ℕ} (p : Configuration n) : Prop :=
  ∀ i j : Fin n, i ≠ j → p i ≠ p j

noncomputable def energy {n : ℕ} (p : Configuration n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then (1 / Real.sqrt (sqDistance (p i) (p j))) else 0

/-- Precise meaning of "this proposed configuration is a global minimizer". -/
def IsGlobalMinimum {n : ℕ} (candidate : Configuration n) : Prop :=
  OnUnitSphere candidate ∧ NoCollisions candidate ∧
  ∀ p : Configuration n,
    OnUnitSphere p → NoCollisions p → energy candidate ≤ energy p

/-- Target PROPOSITION for N=5. No proof is supplied. -/
def N5Target : Prop :=
  ∀ p : Configuration 5,
    OnUnitSphere p → NoCollisions p →
      ((1 / 2 : ℝ) + 3 * Real.sqrt 2 + Real.sqrt 3) ≤ energy p

/-- Targets for N=7, N=9, N=10, once rigorously certified candidates exist. -/
def N7Target (candidate : Configuration 7) : Prop := IsGlobalMinimum candidate
def N9Target (candidate : Configuration 9) : Prop := IsGlobalMinimum candidate
def N10Target (candidate : Configuration 10) : Prop := IsGlobalMinimum candidate

end Thomson
