import SideReady42
import SideAll42
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.Prism.Route.Cash42
theorem bandSide42 : ∀ k : ℕ, k ≤ 4 →
    RootCover.Band (RootCover.grid 50 16 k) (RootCover.grid 50 16 (k+1)) :=
  physical42 ready42 Thomson.Radix.PairPaid.prices allSide42
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.bandSide42
