import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import Cold4Bill
import Cold4Accept
namespace Thomson.Radix.Cold4
open Thomson.Radix.Sieve Thomson.DigitRoute Thomson.DigitRoute.Compact Thomson.DigitRoute.ColdTiles.All
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
open Thomson.PairEdge Thomson.PairModel
theorem positive (p : Config) (hs : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) tetra := by
  exact receipt RouteAtlas.ok Staging.D8.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D8.ok (Cold.U7A.ok Swift.D8.soundLite))
    (paid_lift Staging.D7.ok (Cold.U7E.ok Swift.D7.soundLite))
    (paid_lift Staging.D6.ok (Cold.U7G.ok Swift.D6.soundLite))
    entry accepted bill hs e
#check positive
#print axioms positive
end
end Thomson.Radix.Cold4
