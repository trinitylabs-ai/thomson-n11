import ColdTilesAll
import PairModelRouteWitnessData
namespace Thomson.DigitRoute.ColdTiles.All
open Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
def result : Triple := ⟨(Int.ofNat (laneBytes% 1000000000000601)),(Int.ofNat (laneBytes% 1000000000000602)),(Int.ofNat (laneBytes% 1000000000000603))⟩
end
end Thomson.DigitRoute.ColdTiles.All
