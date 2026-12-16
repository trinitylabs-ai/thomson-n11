import PairModelContract
import PairModelRouteOut6AllIndex
import PairModelRouteUnion6A
import PairModelRouteUnion6E
import PairModelRouteUnion6G
namespace Thomson.DigitRoute.Close6
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output6.All
theorem accepted : Take spec RouteAtlas.rule Sources.U6A.out Sources.U6E.out Sources.U6G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close6
