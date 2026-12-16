import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import PairModelRouteD8Bill
import PairModelRouteD8Accepted
namespace Thomson.DigitRoute.Close8
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output8.All
open Thomson.PairEdge Thomson.PairModel
theorem physical {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) U8.local4 := by
  exact receipt RouteAtlas.ok Staging.D7.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D7.ok (Sources.U8A.ok Swift.D7.soundLite))
    (paid_lift Staging.D6.ok (Sources.U8E.ok Swift.D6.soundLite))
    (paid_lift Staging.D5.ok (Sources.U8G.ok Swift.D5.soundLite))
    entry accepted bill hu e
#print axioms physical
end
end Thomson.DigitRoute.Close8
