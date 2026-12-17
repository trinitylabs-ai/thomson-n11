import SideReady60
import SideAll60
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash60

/-- One symbolic application for the twelve intervals from .48 through .60. -/
theorem bandSide60 (k : ℕ) (hl : 3 ≤ k) (hu : k ≤ 14) :
    RootCover.Band (RootCover.grid 100 45 k) (RootCover.grid 100 45 (k+1)) := by
  have h₀ : (3 : ℝ) ≤ k := by exact_mod_cast hl
  have h₁ : (k : ℝ) ≤ 14 := by exact_mod_cast hu
  apply physical60 (L:=3/5) ready60 Thomson.Radix.PairPaid.prices allSide60
  all_goals simp only [RootCover.grid, Nat.cast_add, Nat.cast_one] <;> linarith only [h₀,h₁]

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide60
