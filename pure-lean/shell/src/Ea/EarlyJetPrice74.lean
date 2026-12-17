import EarlyJetPrice74Int
import EarlyJetBlossom

/-! Common semantics of Q42 physical terms.  The j-index refers to the
same chosen parity basis in every coefficient. -/
namespace Thomson.EarlyJet.Price74
open Finset
noncomputable section
abbrev Dir := Fin 19 → ℝ
abbrev Four := Fin 4 → ℝ
def Local.y (p : Local) (x : Dir) (i : Fin 4) : ℝ :=
  ∑ j, (p.coeff i j:ℝ) / B * x j
def Term.monomial (t : Term) (y : Four) : ℝ :=
  y 0 ^ t.a * y 1 ^ t.b * y 2 ^ t.c * y 3 ^ t.d
def Term.eval (t : Term) (y : Four) := (t.q : ℝ) / B * t.monomial y
def Term.level (t : Term) (y : Four) (k : ℕ) :=
  if t.deg = k then t.eval y else 0
def Local.level (p : Local) (x : Dir) (k : ℕ) : ℝ :=
  (p.terms.map fun t => t.level (p.y x) k).sum
def c (data : Fin 55 → Local) (x : Dir) (k : ℕ) : ℝ :=
  ∑ n, (data n).level x k
theorem posB : (0:ℝ) < B := by norm_num [B]
end
end Thomson.EarlyJet.Price74
