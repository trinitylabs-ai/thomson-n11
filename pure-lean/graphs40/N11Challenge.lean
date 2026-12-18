import N11RootFacts
import EnergySymmetry

/-!
Specification of the eleven-point Coulomb problem. Neither graph labels nor
energy thresholds occur in the target. Parameters fix the frame of the
candidate only. Competitors are arbitrary ordered tuples on the sphere.
-/
namespace Thomson.N11Challenge
open ThomsonN11ChartData

/-- The exact chart root in the closed cube of coordinate radius 10⁻¹⁸. -/
def IsCandidate (z : Parameters) : Prop :=
  z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0

/-- One orthogonal map (possibly a reflection) and one permutation for all 11 points. -/
def Congruent (p q : Configuration 11) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
    ColumnsOrthonormal B ∧ rotate B (p ∘ σ) = q

def ParameterExistsUnique : Prop := ∃! z : Parameters, IsCandidate z

/-- Includes unit length and distinctness for the candidate itself. -/
def GlobalOptimality : Prop :=
  ∀ z : Parameters, IsCandidate z → IsGlobalMinimum (configuration z)

def GlobalUniqueness : Prop :=
  ∀ z : Parameters, IsCandidate z → ∀ p : Configuration 11,
    OnUnitSphere p → NoCollisions p →
      (energy p = energy (configuration z) ↔ Congruent p (configuration z))

def CompleteTarget : Prop := ParameterExistsUnique ∧ GlobalOptimality ∧ GlobalUniqueness

end Thomson.N11Challenge
