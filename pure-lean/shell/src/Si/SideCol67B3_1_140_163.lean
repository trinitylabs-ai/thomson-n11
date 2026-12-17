import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_140_163 : List Nat := [prismNat% 67000000030140,prismNat% 67000000030141,prismNat% 67000000030142,prismNat% 67000000030143,prismNat% 67000000030144,prismNat% 67000000030145,prismNat% 67000000030146,prismNat% 67000000030147,prismNat% 67000000030148,prismNat% 67000000030149,prismNat% 67000000030150,prismNat% 67000000030151,prismNat% 67000000030152,prismNat% 67000000030153,prismNat% 67000000030154,prismNat% 67000000030155,prismNat% 67000000030156,prismNat% 67000000030157,prismNat% 67000000030158,prismNat% 67000000030159,prismNat% 67000000030160,prismNat% 67000000030161,prismNat% 67000000030162]
def mass_1_140_163 : Int := Stream.word (prismNat% 67001031140163)
theorem proved_1_140_163 : Run g1 (trace g1 (zeros base)) base cols_1_140_163 mass_1_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_140_163
end
end Thomson.Prism.Route.B3.Side67
