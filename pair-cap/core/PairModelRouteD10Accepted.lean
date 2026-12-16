import Price10A
import PairModelRouteOut10AllIndex
import PairModelRouteUnion10A
import PairModelRouteUnion10E
import PairModelRouteUnion10G
namespace Thomson.DigitRoute.Close10
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output10.All
theorem accepted : Take spec RouteAtlas.rule Sources.U10A.out Sources.U10E.out Sources.U10G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close10
