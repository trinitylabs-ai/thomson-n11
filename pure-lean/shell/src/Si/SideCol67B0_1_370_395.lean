import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_370_395 : List Nat := [prismNat% 67000000000370,prismNat% 67000000000371,prismNat% 67000000000372,prismNat% 67000000000373,prismNat% 67000000000374,prismNat% 67000000000375,prismNat% 67000000000376,prismNat% 67000000000377,prismNat% 67000000000378,prismNat% 67000000000379,prismNat% 67000000000380,prismNat% 67000000000381,prismNat% 67000000000382,prismNat% 67000000000383,prismNat% 67000000000384,prismNat% 67000000000385,prismNat% 67000000000386,prismNat% 67000000000387,prismNat% 67000000000388,prismNat% 67000000000389,prismNat% 67000000000390,prismNat% 67000000000391,prismNat% 67000000000392,prismNat% 67000000000393,prismNat% 67000000000394]
def mass_1_370_395 : Int := Stream.word (prismNat% 67001001370395)
theorem proved_1_370_395 : Run g1 (trace g1 (zeros base)) base cols_1_370_395 mass_1_370_395 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_370_395
end
end Thomson.Prism.Route.B0.Side67
