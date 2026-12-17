import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_140_163 : List Nat := [prismNat% 73000000030140,prismNat% 73000000030141,prismNat% 73000000030142,prismNat% 73000000030143,prismNat% 73000000030144,prismNat% 73000000030145,prismNat% 73000000030146,prismNat% 73000000030147,prismNat% 73000000030148,prismNat% 73000000030149,prismNat% 73000000030150,prismNat% 73000000030151,prismNat% 73000000030152,prismNat% 73000000030153,prismNat% 73000000030154,prismNat% 73000000030155,prismNat% 73000000030156,prismNat% 73000000030157,prismNat% 73000000030158,prismNat% 73000000030159,prismNat% 73000000030160,prismNat% 73000000030161,prismNat% 73000000030162]
def mass_2_140_163 : Int := Stream.word (prismNat% 73001032140163)
theorem proved_2_140_163 : Run g2 (trace g2 (zeros base)) base cols_2_140_163 mass_2_140_163 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_140_163
end
end Thomson.Prism.Route.B3.Side73
