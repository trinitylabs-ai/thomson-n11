import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_345_370 : List Nat := [prismNat% 60000000000345,prismNat% 60000000000346,prismNat% 60000000000347,prismNat% 60000000000348,prismNat% 60000000000349,prismNat% 60000000000350,prismNat% 60000000000351,prismNat% 60000000000352,prismNat% 60000000000353,prismNat% 60000000000354,prismNat% 60000000000355,prismNat% 60000000000356,prismNat% 60000000000357,prismNat% 60000000000358,prismNat% 60000000000359,prismNat% 60000000000360,prismNat% 60000000000361,prismNat% 60000000000362,prismNat% 60000000000363,prismNat% 60000000000364,prismNat% 60000000000365,prismNat% 60000000000366,prismNat% 60000000000367,prismNat% 60000000000368,prismNat% 60000000000369]
def mass_0_345_370 : Int := Stream.word (prismNat% 60001000345370)
theorem proved_0_345_370 : Run g0 (trace g0 (zeros base)) base cols_0_345_370 mass_0_345_370 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_345_370
end
end Thomson.Prism.Route.B0.Side60
