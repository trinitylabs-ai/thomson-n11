import SideReady48
import SideAll48
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash48

/-- The same paid Gram controls all three registered radial intervals. -/
theorem bandSide48 : ∀ k : ℕ, k ≤ 2 →
    RootCover.Band (RootCover.grid 100 45 k) (RootCover.grid 100 45 (k+1)) := by
  intro k hk
  apply physical48 (L:=12/25) ready48 Thomson.Radix.PairPaid.prices allSide48
  all_goals interval_cases k <;> norm_num [RootCover.grid]

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide48
