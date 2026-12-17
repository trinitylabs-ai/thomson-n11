import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_140_163 : List Nat := [prismNat% 69000000030140,prismNat% 69000000030141,prismNat% 69000000030142,prismNat% 69000000030143,prismNat% 69000000030144,prismNat% 69000000030145,prismNat% 69000000030146,prismNat% 69000000030147,prismNat% 69000000030148,prismNat% 69000000030149,prismNat% 69000000030150,prismNat% 69000000030151,prismNat% 69000000030152,prismNat% 69000000030153,prismNat% 69000000030154,prismNat% 69000000030155,prismNat% 69000000030156,prismNat% 69000000030157,prismNat% 69000000030158,prismNat% 69000000030159,prismNat% 69000000030160,prismNat% 69000000030161,prismNat% 69000000030162]
def mass_0_140_163 : Int := Stream.word (prismNat% 69001030140163)
theorem proved_0_140_163 : Run g0 (trace g0 (zeros base)) base cols_0_140_163 mass_0_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_140_163
end
end Thomson.Prism.Route.B3.Side69
