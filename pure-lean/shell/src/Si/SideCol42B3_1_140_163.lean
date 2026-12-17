import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_140_163 : List Nat := [prismNat% 42000000030140,prismNat% 42000000030141,prismNat% 42000000030142,prismNat% 42000000030143,prismNat% 42000000030144,prismNat% 42000000030145,prismNat% 42000000030146,prismNat% 42000000030147,prismNat% 42000000030148,prismNat% 42000000030149,prismNat% 42000000030150,prismNat% 42000000030151,prismNat% 42000000030152,prismNat% 42000000030153,prismNat% 42000000030154,prismNat% 42000000030155,prismNat% 42000000030156,prismNat% 42000000030157,prismNat% 42000000030158,prismNat% 42000000030159,prismNat% 42000000030160,prismNat% 42000000030161,prismNat% 42000000030162]
def mass_1_140_163 : Int := Stream.word (prismNat% 42001031140163)
theorem proved_1_140_163 : Run g1 (trace g1 (zeros base)) base cols_1_140_163 mass_1_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_140_163
end
end Thomson.Prism.Route.B3.Side42
