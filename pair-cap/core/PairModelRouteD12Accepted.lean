import Price12A
import PairModelRouteOut12AllIndex
import PairModelRouteUnion12A
import PairModelRouteUnion12E
import PairModelRouteUnion12G
namespace Thomson.DigitRoute.Close12
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output12.All
theorem accepted : Take spec RouteAtlas.rule Sources.U12A.out Sources.U12E.out Sources.U12G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close12
