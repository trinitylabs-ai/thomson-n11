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
theorem bill : Check spec cloth.length 1 (1297 * (Staging.D8.s.n * 2^Staging.D8.s.a)^2) (1716 * (Staging.D7.s.n * 2^Staging.D7.s.a)^2) (618 * (Staging.D6.s.n * 2^Staging.D6.s.a)^2) tetra.2 q := by
  constructor <;> decide +kernel
#print axioms bill
end
end Thomson.Radix.Cold4
