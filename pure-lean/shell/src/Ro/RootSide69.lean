import SideReady69
import SideAll69
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash69

/-- Share the same Gram and pair price theorems across the last two registered bands. -/
theorem bandSide69 (k : ℕ) (hl : 22 ≤ k) (hu : k ≤ 23) :
    RootCover.Band (RootCover.grid 100 45 k) (RootCover.grid 100 45 (k+1)) := by
  have h₀ : (22 : ℝ) ≤ k := by exact_mod_cast hl
  have h₁ : (k : ℝ) ≤ 23 := by exact_mod_cast hu
  apply physical69 (L:=69/100) ready69 Thomson.Radix.PairPaid.prices allSide69
  all_goals simp only [RootCover.grid, Nat.cast_add, Nat.cast_one] <;> linarith only [h₀,h₁]

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide69
