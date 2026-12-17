import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_140_163 : List Nat := [prismNat% 60000000030140,prismNat% 60000000030141,prismNat% 60000000030142,prismNat% 60000000030143,prismNat% 60000000030144,prismNat% 60000000030145,prismNat% 60000000030146,prismNat% 60000000030147,prismNat% 60000000030148,prismNat% 60000000030149,prismNat% 60000000030150,prismNat% 60000000030151,prismNat% 60000000030152,prismNat% 60000000030153,prismNat% 60000000030154,prismNat% 60000000030155,prismNat% 60000000030156,prismNat% 60000000030157,prismNat% 60000000030158,prismNat% 60000000030159,prismNat% 60000000030160,prismNat% 60000000030161,prismNat% 60000000030162]
def mass_1_140_163 : Int := Stream.word (prismNat% 60001031140163)
theorem proved_1_140_163 : Run g1 (trace g1 (zeros base)) base cols_1_140_163 mass_1_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_140_163
end
end Thomson.Prism.Route.B3.Side60
