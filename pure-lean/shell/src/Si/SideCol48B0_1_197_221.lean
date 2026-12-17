import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_197_221 : List Nat := [prismNat% 48000000000197,prismNat% 48000000000198,prismNat% 48000000000199,prismNat% 48000000000200,prismNat% 48000000000201,prismNat% 48000000000202,prismNat% 48000000000203,prismNat% 48000000000204,prismNat% 48000000000205,prismNat% 48000000000206,prismNat% 48000000000207,prismNat% 48000000000208,prismNat% 48000000000209,prismNat% 48000000000210,prismNat% 48000000000211,prismNat% 48000000000212,prismNat% 48000000000213,prismNat% 48000000000214,prismNat% 48000000000215,prismNat% 48000000000216,prismNat% 48000000000217,prismNat% 48000000000218,prismNat% 48000000000219,prismNat% 48000000000220]
def mass_1_197_221 : Int := Stream.word (prismNat% 48001001197221)
theorem proved_1_197_221 : Run g1 (trace g1 (zeros base)) base cols_1_197_221 mass_1_197_221 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_197_221
end
end Thomson.Prism.Route.B0.Side48
