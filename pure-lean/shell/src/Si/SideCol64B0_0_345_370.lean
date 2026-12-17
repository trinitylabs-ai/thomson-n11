import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_345_370 : List Nat := [prismNat% 64000000000345,prismNat% 64000000000346,prismNat% 64000000000347,prismNat% 64000000000348,prismNat% 64000000000349,prismNat% 64000000000350,prismNat% 64000000000351,prismNat% 64000000000352,prismNat% 64000000000353,prismNat% 64000000000354,prismNat% 64000000000355,prismNat% 64000000000356,prismNat% 64000000000357,prismNat% 64000000000358,prismNat% 64000000000359,prismNat% 64000000000360,prismNat% 64000000000361,prismNat% 64000000000362,prismNat% 64000000000363,prismNat% 64000000000364,prismNat% 64000000000365,prismNat% 64000000000366,prismNat% 64000000000367,prismNat% 64000000000368,prismNat% 64000000000369]
def mass_0_345_370 : Int := Stream.word (prismNat% 64001000345370)
theorem proved_0_345_370 : Run g0 (trace g0 (zeros base)) base cols_0_345_370 mass_0_345_370 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_345_370
end
end Thomson.Prism.Route.B0.Side64
