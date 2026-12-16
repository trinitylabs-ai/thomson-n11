import Price7A
import PairModelRouteOut7AllIndex
import PairModelRouteUnion7A
import PairModelRouteUnion7E
import PairModelRouteUnion7G
namespace Thomson.DigitRoute.Close7
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output7.All
theorem accepted : Take spec RouteAtlas.rule Sources.U7A.out Sources.U7E.out Sources.U7G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.DigitRoute.Close7
