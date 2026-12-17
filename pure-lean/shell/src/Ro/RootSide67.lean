import SideReady67
import SideAll67
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash67

/-- Share the same Gram and pair price theorems across the three registered bands. -/
theorem bandSide67 (k : ℕ) (hl : 19 ≤ k) (hu : k ≤ 21) :
    RootCover.Band (RootCover.grid 100 45 k) (RootCover.grid 100 45 (k+1)) := by
  have h₀ : (19 : ℝ) ≤ k := by exact_mod_cast hl
  have h₁ : (k : ℝ) ≤ 21 := by exact_mod_cast hu
  apply physical67 (L:=67/100) ready67 Thomson.Radix.PairPaid.prices allSide67
  all_goals simp only [RootCover.grid, Nat.cast_add, Nat.cast_one] <;> linarith only [h₀,h₁]

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide67
