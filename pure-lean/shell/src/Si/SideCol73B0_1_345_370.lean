import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_345_370 : List Nat := [prismNat% 73000000000345,prismNat% 73000000000346,prismNat% 73000000000347,prismNat% 73000000000348,prismNat% 73000000000349,prismNat% 73000000000350,prismNat% 73000000000351,prismNat% 73000000000352,prismNat% 73000000000353,prismNat% 73000000000354,prismNat% 73000000000355,prismNat% 73000000000356,prismNat% 73000000000357,prismNat% 73000000000358,prismNat% 73000000000359,prismNat% 73000000000360,prismNat% 73000000000361,prismNat% 73000000000362,prismNat% 73000000000363,prismNat% 73000000000364,prismNat% 73000000000365,prismNat% 73000000000366,prismNat% 73000000000367,prismNat% 73000000000368,prismNat% 73000000000369]
def mass_1_345_370 : Int := Stream.word (prismNat% 73001001345370)
theorem proved_1_345_370 : Run g1 (trace g1 (zeros base)) base cols_1_345_370 mass_1_345_370 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_345_370
end
end Thomson.Prism.Route.B0.Side73
