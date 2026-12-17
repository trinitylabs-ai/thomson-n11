import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_345_370 : List Nat := [prismNat% 67000000000345,prismNat% 67000000000346,prismNat% 67000000000347,prismNat% 67000000000348,prismNat% 67000000000349,prismNat% 67000000000350,prismNat% 67000000000351,prismNat% 67000000000352,prismNat% 67000000000353,prismNat% 67000000000354,prismNat% 67000000000355,prismNat% 67000000000356,prismNat% 67000000000357,prismNat% 67000000000358,prismNat% 67000000000359,prismNat% 67000000000360,prismNat% 67000000000361,prismNat% 67000000000362,prismNat% 67000000000363,prismNat% 67000000000364,prismNat% 67000000000365,prismNat% 67000000000366,prismNat% 67000000000367,prismNat% 67000000000368,prismNat% 67000000000369]
def mass_1_345_370 : Int := Stream.word (prismNat% 67001001345370)
theorem proved_1_345_370 : Run g1 (trace g1 (zeros base)) base cols_1_345_370 mass_1_345_370 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_345_370
end
end Thomson.Prism.Route.B0.Side67
