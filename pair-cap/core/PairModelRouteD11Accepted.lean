import Price11A
import PairModelRouteOut11AllIndex
import PairModelRouteUnion11A
import PairModelRouteUnion11E
import PairModelRouteUnion11G
namespace Thomson.DigitRoute.Close11
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output11.All
theorem accepted : Take spec RouteAtlas.rule Sources.U11A.out Sources.U11E.out Sources.U11G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close11
