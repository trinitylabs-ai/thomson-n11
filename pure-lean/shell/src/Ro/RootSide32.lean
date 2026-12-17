import ShellPhysicalKLBundleSide12
import ShellPhysicalKLBundleSideBroad
import ShellPhysicalKLBundleFix28
import ShellPhysicalKLBundleFix35
import ShellPhysicalKLBundleFix48
import ShellPhysicalKLBundleFix54
import PrismGoal32
import PairOnly

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
def sideAll32 : Finset (Fin 55) := ((sSide12 ∪ (sSideBroad ∪ sFix28)) ∪ (sFix35 ∪ (sFix48 ∪ sFix54)))
theorem coverSide32 : Covers sideAll32 := (join (join hSide12 (join hSideBroad hFix28)) (join hFix35 (join hFix48 hFix54)))
theorem allSide32 : ∀ n, IntervalOne n :=
  fun n => coverSide32 n ((by decide +kernel : ∀ i, i ∈ sideAll32) n)
theorem bandSide32 : ∀ k : ℕ, k ≤ 4 →
    RootCover.Band (RootCover.grid 50 11 k) (RootCover.grid 50 11 (k+1)) :=
  Thomson.Prism.Route.physical32 Thomson.Radix.PairPaid.prices allSide32
#print axioms allSide32
#print axioms bandSide32
end
end Thomson.PackedShell.Stencil.IntervalPool
