import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import PairModelRouteD10Bill
import PairModelRouteD10Accepted
namespace Thomson.DigitRoute.Close10
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output10.All
open Thomson.PairEdge Thomson.PairModel
theorem physical {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) U10.local4 := by
  exact receipt RouteAtlas.ok Staging.D6.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D6.ok (Sources.U10A.ok Swift.D6.soundLite))
    (paid_lift Staging.D5.ok (Sources.U10E.ok Swift.D5.soundLite))
    (paid_lift Staging.D4.ok (Sources.U10G.ok Swift.D4.soundLite))
    entry accepted bill hu e
#print axioms physical
end
end Thomson.DigitRoute.Close10
