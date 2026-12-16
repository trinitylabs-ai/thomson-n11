import EarlyPairData

/-! Exact homogeneous integer prices for all 55 dot cubic minors.
e, f are the sum and product of the *numerators* of the two positive
chords, d is their common denominator. -/
namespace Thomson.EarlyJet.Integral
open EarlyPair

def E (i j : Fin 11) := ((row i j).2.1 : Int) + (row i j).2.2
def F (i j : Fin 11) := ((row i j).2.1 : Int) * (row i j).2.2
def Z (e f : Int) : Int := 2*e^3*f^3
def A (e f d : Int) := (-e^6 + 3*e^4*f - 4*e^2*f^2 - 3*f^3)*d^3
def B (e f d : Int) := (2*e^4 - 2*e^2*f - 3*f^2)*d^5
def C (e f d : Int) := -(e^2 + f)*d^7
def b1 (e f d : Int) := -2*A e f d - 8*B e f d - 24*C e f d
def b2 (e f d : Int) := 4*B e f d + 24*C e f d
def b3 (e f d : Int) := -8*C e f d
def priced (e f d : Int) : Prop :=
  0 < Z e f ∧
  -13 * Z e f ≤ 10*b1 e f d ∧ 10*b1 e f d ≤ 13 * Z e f ∧
  -21 * Z e f ≤ 10*b2 e f d ∧ 10*b2 e f d ≤ 21 * Z e f ∧
  -24 * Z e f ≤ 10*b3 e f d ∧ 10*b3 e f d ≤ 24 * Z e f

instance (e f d : Int) : Decidable (priced e f d) := by
  unfold priced
  infer_instance

theorem checked : ∀ i j : Fin 11, i < j → priced (E i j) (F i j) D := by
  decide +kernel

end Thomson.EarlyJet.Integral
