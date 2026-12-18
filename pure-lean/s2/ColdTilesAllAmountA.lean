import ColdTilesAllResults
namespace Thomson.DigitRoute.ColdTiles.All
open Thomson.Radix.Sieve
noncomputable section
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
theorem pa : Amount RouteAtlas.rule.a spec cloth result.a :=
  .first _ _ (by decide +kernel)
#print axioms pa
end
end Thomson.DigitRoute.ColdTiles.All
