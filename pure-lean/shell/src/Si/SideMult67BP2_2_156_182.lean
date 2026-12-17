import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_156_182 : List Nat := [prismNat% 67000000140156,prismNat% 67000000140157,prismNat% 67000000140158,prismNat% 67000000140159,prismNat% 67000000140160,prismNat% 67000000140161,prismNat% 67000000140162,prismNat% 67000000140163,prismNat% 67000000140164,prismNat% 67000000140165,prismNat% 67000000140166,prismNat% 67000000140167,prismNat% 67000000140168,prismNat% 67000000140169,prismNat% 67000000140170,prismNat% 67000000140171,prismNat% 67000000140172,prismNat% 67000000140173,prismNat% 67000000140174,prismNat% 67000000140175,prismNat% 67000000140176,prismNat% 67000000140177,prismNat% 67000000140178,prismNat% 67000000140179,prismNat% 67000000140180,prismNat% 67000000140181]
def pay2_2_156_182 : Int := Stream.word (prismNat% 67003022156182)
theorem stamp2_2_156_182 : Run route2 (trace route2 (zeros core)) core list2_2_156_182 pay2_2_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_156_182
end
end Thomson.Prism.Route.Spin42.After67B
