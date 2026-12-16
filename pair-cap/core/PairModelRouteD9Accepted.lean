import Price9A
import PairModelRouteOut9AllIndex
import PairModelRouteUnion9A
import PairModelRouteUnion9E
import PairModelRouteUnion9G
namespace Thomson.DigitRoute.Close9
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output9.All
theorem accepted : Take spec RouteAtlas.rule Sources.U9A.out Sources.U9E.out Sources.U9G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close9
