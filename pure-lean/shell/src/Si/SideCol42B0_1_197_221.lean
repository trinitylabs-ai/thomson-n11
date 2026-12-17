import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_197_221 : List Nat := [prismNat% 42000000000197,prismNat% 42000000000198,prismNat% 42000000000199,prismNat% 42000000000200,prismNat% 42000000000201,prismNat% 42000000000202,prismNat% 42000000000203,prismNat% 42000000000204,prismNat% 42000000000205,prismNat% 42000000000206,prismNat% 42000000000207,prismNat% 42000000000208,prismNat% 42000000000209,prismNat% 42000000000210,prismNat% 42000000000211,prismNat% 42000000000212,prismNat% 42000000000213,prismNat% 42000000000214,prismNat% 42000000000215,prismNat% 42000000000216,prismNat% 42000000000217,prismNat% 42000000000218,prismNat% 42000000000219,prismNat% 42000000000220]
def mass_1_197_221 : Int := Stream.word (prismNat% 42001001197221)
theorem proved_1_197_221 : Run g1 (trace g1 (zeros base)) base cols_1_197_221 mass_1_197_221 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_197_221
end
end Thomson.Prism.Route.B0.Side42
