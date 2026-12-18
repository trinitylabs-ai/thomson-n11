import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Frame quantities for DERIVATION.md §1. -/
namespace Thomson.R731
noncomputable section

variable (X R : Fin 11 → Fin 3 → ℝ)

def frD : ℝ := ∑ i, ∑ k, (X i k - R i k)^2

def frIP : ℝ :=
  ((∑ i, ∑ j, (∑ k, X i k * X j k) * (∑ k, R i k * R j k)) - 11) / 2

def frA (k l : Fin 3) : ℝ :=
  (∑ i, X i k * X i l) - (if k = l then 11/3 else 0)

def frSq (A : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ k, ∑ l, (A k l)^2

def frEta (i : Fin 11) : ℝ :=
  ∑ k, ∑ l, (X i k - R i k) * (X i l - R i l) *
    (frA R k l + (if k = l then 0.11217 else 0))

def frF (d η : ℝ) : ℝ :=
  44/3 - 11*d/6 + d^2/24 +
    (0.28273^2 + 0.28273*0.58 + (1+0.28273/0.58) *
      (0.035592 + 2*d^2/3 + 2*0.11217*d - 2*η)) / 8

end
end Thomson.R731
