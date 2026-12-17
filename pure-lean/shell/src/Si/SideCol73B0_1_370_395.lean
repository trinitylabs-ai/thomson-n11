import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_370_395 : List Nat := [prismNat% 73000000000370,prismNat% 73000000000371,prismNat% 73000000000372,prismNat% 73000000000373,prismNat% 73000000000374,prismNat% 73000000000375,prismNat% 73000000000376,prismNat% 73000000000377,prismNat% 73000000000378,prismNat% 73000000000379,prismNat% 73000000000380,prismNat% 73000000000381,prismNat% 73000000000382,prismNat% 73000000000383,prismNat% 73000000000384,prismNat% 73000000000385,prismNat% 73000000000386,prismNat% 73000000000387,prismNat% 73000000000388,prismNat% 73000000000389,prismNat% 73000000000390,prismNat% 73000000000391,prismNat% 73000000000392,prismNat% 73000000000393,prismNat% 73000000000394]
def mass_1_370_395 : Int := Stream.word (prismNat% 73001001370395)
theorem proved_1_370_395 : Run g1 (trace g1 (zeros base)) base cols_1_370_395 mass_1_370_395 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_370_395
end
end Thomson.Prism.Route.B0.Side73
