import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_140_163 : List Nat := [prismNat% 48000000030140,prismNat% 48000000030141,prismNat% 48000000030142,prismNat% 48000000030143,prismNat% 48000000030144,prismNat% 48000000030145,prismNat% 48000000030146,prismNat% 48000000030147,prismNat% 48000000030148,prismNat% 48000000030149,prismNat% 48000000030150,prismNat% 48000000030151,prismNat% 48000000030152,prismNat% 48000000030153,prismNat% 48000000030154,prismNat% 48000000030155,prismNat% 48000000030156,prismNat% 48000000030157,prismNat% 48000000030158,prismNat% 48000000030159,prismNat% 48000000030160,prismNat% 48000000030161,prismNat% 48000000030162]
def mass_0_140_163 : Int := Stream.word (prismNat% 48001030140163)
theorem proved_0_140_163 : Run g0 (trace g0 (zeros base)) base cols_0_140_163 mass_0_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_140_163
end
end Thomson.Prism.Route.B3.Side48
