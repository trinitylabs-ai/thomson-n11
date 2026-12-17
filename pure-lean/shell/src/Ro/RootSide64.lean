import SideReady64
import SideAll64
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash64

/-- Share the same Gram and pair price theorems across the four registered bands. -/
theorem bandSide64 (k : ℕ) (hl : 15 ≤ k) (hu : k ≤ 18) :
    RootCover.Band (RootCover.grid 100 45 k) (RootCover.grid 100 45 (k+1)) := by
  have h₀ : (15 : ℝ) ≤ k := by exact_mod_cast hl
  have h₁ : (k : ℝ) ≤ 18 := by exact_mod_cast hu
  apply physical64 (L:=16/25) ready64 Thomson.Radix.PairPaid.prices allSide64
  all_goals simp only [RootCover.grid, Nat.cast_add, Nat.cast_one] <;> linarith only [h₀,h₁]

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide64
