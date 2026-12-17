import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_156_182 : List Nat := [prismNat% 67000000150156,prismNat% 67000000150157,prismNat% 67000000150158,prismNat% 67000000150159,prismNat% 67000000150160,prismNat% 67000000150161,prismNat% 67000000150162,prismNat% 67000000150163,prismNat% 67000000150164,prismNat% 67000000150165,prismNat% 67000000150166,prismNat% 67000000150167,prismNat% 67000000150168,prismNat% 67000000150169,prismNat% 67000000150170,prismNat% 67000000150171,prismNat% 67000000150172,prismNat% 67000000150173,prismNat% 67000000150174,prismNat% 67000000150175,prismNat% 67000000150176,prismNat% 67000000150177,prismNat% 67000000150178,prismNat% 67000000150179,prismNat% 67000000150180,prismNat% 67000000150181]
def pay2_3_156_182 : Int := Stream.word (prismNat% 67003032156182)
theorem stamp2_3_156_182 : Run route2 (trace route2 (zeros core)) core list2_3_156_182 pay2_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_156_182
end
end Thomson.Prism.Route.Spin42.After67B
