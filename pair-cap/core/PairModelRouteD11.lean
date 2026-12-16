import BatchPairRouteBill
import PairModelRouteCompactJ433
import PairModelRouteLiteSound
import PairModelRouteD11Bill
import PairModelRouteD11Accepted
namespace Thomson.DigitRoute.Close11
open Thomson.Radix Thomson.Radix.Sieve Thomson.DigitRoute.Compact
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
open Output11.All
open Thomson.PairEdge Thomson.PairModel
theorem physical {p : Config} (hu : OnUnitSphere p) (e : Edge) :
    0 ≤ Collection.price (Collection.B6.DX p e) U11.local4 := by
  exact receipt RouteAtlas.ok Staging.D6.ok.fields (by decide +kernel)
    (by decide +kernel)
    (paid_lift Staging.D6.ok (Sources.U11A.ok Swift.D6.soundLite))
    (paid_lift Staging.D5.ok (Sources.U11E.ok Swift.D5.soundLite))
    (paid_lift Staging.D4.ok (Sources.U11G.ok Swift.D4.soundLite))
    entry accepted bill hu e
#print axioms physical
end
end Thomson.DigitRoute.Close11
