import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_370_395 : List Nat := [prismNat% 48000000000370,prismNat% 48000000000371,prismNat% 48000000000372,prismNat% 48000000000373,prismNat% 48000000000374,prismNat% 48000000000375,prismNat% 48000000000376,prismNat% 48000000000377,prismNat% 48000000000378,prismNat% 48000000000379,prismNat% 48000000000380,prismNat% 48000000000381,prismNat% 48000000000382,prismNat% 48000000000383,prismNat% 48000000000384,prismNat% 48000000000385,prismNat% 48000000000386,prismNat% 48000000000387,prismNat% 48000000000388,prismNat% 48000000000389,prismNat% 48000000000390,prismNat% 48000000000391,prismNat% 48000000000392,prismNat% 48000000000393,prismNat% 48000000000394]
def mass_2_370_395 : Int := Stream.word (prismNat% 48001002370395)
theorem proved_2_370_395 : Run g2 (trace g2 (zeros base)) base cols_2_370_395 mass_2_370_395 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_370_395
end
end Thomson.Prism.Route.B0.Side48
