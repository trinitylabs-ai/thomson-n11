import Svec
import Mathlib.Algebra.BigOperators.Fin
set_option Elab.async false
namespace Pad
open LocalPSD
variable {m : Nat}
def vec (r : Nat) (b : Fin m → ℝ) : Fin (m+r) → ℝ :=
  Fin.addCases b (fun _ => 0)
def mat (r : Nat) (A : Fin m → Fin m → ℝ) (i j : Fin (m+r)) : ℝ :=
  Fin.addCases (fun a => vec r (A a) j) (fun _ => 0) i

theorem lift (r : Nat) (A : Fin m → Fin m → ℝ) (b : Fin m → ℝ)
    (h : ∀ y, 0 ≤ quad A y + ∑ i, b i * y i ^ 2) (x : Fin (m+r) → ℝ) :
    0 ≤ quad (mat r A) x + ∑ i, vec r b i * x i ^ 2 := by
  have small := h (fun i => x (Fin.castAdd r i))
  unfold quad at *
  simp only [Fin.sum_univ_add, mat, vec, Fin.addCases_left, Fin.addCases_right,
             mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact small
#print axioms lift
end Pad
