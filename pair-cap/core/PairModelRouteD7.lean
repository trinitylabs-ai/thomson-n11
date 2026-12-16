import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import PairModelRouteD7Bill
import PairModelRouteD7Accepted
namespace Thomson.DigitRoute.Close7
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output7.All
open Thomson.PairEdge Thomson.PairModel
theorem physical {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) U7.local4 := by
  exact receipt RouteAtlas.ok Staging.D8.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D8.ok (Sources.U7A.ok Swift.D8.soundLite))
    (paid_lift Staging.D7.ok (Sources.U7E.ok Swift.D7.soundLite))
    (paid_lift Staging.D6.ok (Sources.U7G.ok Swift.D6.soundLite))
    entry accepted bill hu e
#print axioms physical
end
end Thomson.DigitRoute.Close7
