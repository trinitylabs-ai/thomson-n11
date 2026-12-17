import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_345_370 : List Nat := [prismNat% 48000000000345,prismNat% 48000000000346,prismNat% 48000000000347,prismNat% 48000000000348,prismNat% 48000000000349,prismNat% 48000000000350,prismNat% 48000000000351,prismNat% 48000000000352,prismNat% 48000000000353,prismNat% 48000000000354,prismNat% 48000000000355,prismNat% 48000000000356,prismNat% 48000000000357,prismNat% 48000000000358,prismNat% 48000000000359,prismNat% 48000000000360,prismNat% 48000000000361,prismNat% 48000000000362,prismNat% 48000000000363,prismNat% 48000000000364,prismNat% 48000000000365,prismNat% 48000000000366,prismNat% 48000000000367,prismNat% 48000000000368,prismNat% 48000000000369]
def mass_2_345_370 : Int := Stream.word (prismNat% 48001002345370)
theorem proved_2_345_370 : Run g2 (trace g2 (zeros base)) base cols_2_345_370 mass_2_345_370 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_345_370
end
end Thomson.Prism.Route.B0.Side48
