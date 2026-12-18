import ColdTetra
import ColdTilesAllIndex
import ColdUnionA
import ColdUnionE
import ColdUnionG
namespace Thomson.Radix.Cold4
open Thomson.Radix.Sieve Thomson.DigitRoute Thomson.DigitRoute.Compact Thomson.DigitRoute.ColdTiles.All
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
theorem accepted : Take spec RouteAtlas.rule Cold.U7A.out Cold.U7E.out Cold.U7G.out result := by
  constructor <;> decide +kernel
#print axioms accepted
end
end Thomson.Radix.Cold4
