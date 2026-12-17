import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_197_221 : List Nat := [prismNat% 67000000000197,prismNat% 67000000000198,prismNat% 67000000000199,prismNat% 67000000000200,prismNat% 67000000000201,prismNat% 67000000000202,prismNat% 67000000000203,prismNat% 67000000000204,prismNat% 67000000000205,prismNat% 67000000000206,prismNat% 67000000000207,prismNat% 67000000000208,prismNat% 67000000000209,prismNat% 67000000000210,prismNat% 67000000000211,prismNat% 67000000000212,prismNat% 67000000000213,prismNat% 67000000000214,prismNat% 67000000000215,prismNat% 67000000000216,prismNat% 67000000000217,prismNat% 67000000000218,prismNat% 67000000000219,prismNat% 67000000000220]
def mass_0_197_221 : Int := Stream.word (prismNat% 67001000197221)
theorem proved_0_197_221 : Run g0 (trace g0 (zeros base)) base cols_0_197_221 mass_0_197_221 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_197_221
end
end Thomson.Prism.Route.B0.Side67
