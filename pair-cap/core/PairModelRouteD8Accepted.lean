import Price8A
import PairModelRouteOut8AllIndex
import PairModelRouteUnion8A
import PairModelRouteUnion8E
import PairModelRouteUnion8G
namespace Thomson.DigitRoute.Close8
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output8.All
theorem accepted : Take spec RouteAtlas.rule Sources.U8A.out Sources.U8E.out Sources.U8G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close8
