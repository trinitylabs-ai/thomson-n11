import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_140_163 : List Nat := [prismNat% 64000000030140,prismNat% 64000000030141,prismNat% 64000000030142,prismNat% 64000000030143,prismNat% 64000000030144,prismNat% 64000000030145,prismNat% 64000000030146,prismNat% 64000000030147,prismNat% 64000000030148,prismNat% 64000000030149,prismNat% 64000000030150,prismNat% 64000000030151,prismNat% 64000000030152,prismNat% 64000000030153,prismNat% 64000000030154,prismNat% 64000000030155,prismNat% 64000000030156,prismNat% 64000000030157,prismNat% 64000000030158,prismNat% 64000000030159,prismNat% 64000000030160,prismNat% 64000000030161,prismNat% 64000000030162]
def mass_0_140_163 : Int := Stream.word (prismNat% 64001030140163)
theorem proved_0_140_163 : Run g0 (trace g0 (zeros base)) base cols_0_140_163 mass_0_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_140_163
end
end Thomson.Prism.Route.B3.Side64
