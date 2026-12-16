import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import PairModelRouteD9Bill
import PairModelRouteD9Accepted
namespace Thomson.DigitRoute.Close9
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output9.All
open Thomson.PairEdge Thomson.PairModel
theorem physical {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) U9.local4 := by
  exact receipt RouteAtlas.ok Staging.D7.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D7.ok (Sources.U9A.ok Swift.D7.soundLite))
    (paid_lift Staging.D6.ok (Sources.U9E.ok Swift.D6.soundLite))
    (paid_lift Staging.D5.ok (Sources.U9G.ok Swift.D5.soundLite))
    entry accepted bill hu e
#print axioms physical
end
end Thomson.DigitRoute.Close9
