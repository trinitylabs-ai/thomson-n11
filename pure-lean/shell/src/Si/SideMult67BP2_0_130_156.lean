import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_130_156 : List Nat := [prismNat% 67000000120130,prismNat% 67000000120131,prismNat% 67000000120132,prismNat% 67000000120133,prismNat% 67000000120134,prismNat% 67000000120135,prismNat% 67000000120136,prismNat% 67000000120137,prismNat% 67000000120138,prismNat% 67000000120139,prismNat% 67000000120140,prismNat% 67000000120141,prismNat% 67000000120142,prismNat% 67000000120143,prismNat% 67000000120144,prismNat% 67000000120145,prismNat% 67000000120146,prismNat% 67000000120147,prismNat% 67000000120148,prismNat% 67000000120149,prismNat% 67000000120150,prismNat% 67000000120151,prismNat% 67000000120152,prismNat% 67000000120153,prismNat% 67000000120154,prismNat% 67000000120155]
def pay2_0_130_156 : Int := Stream.word (prismNat% 67003002130156)
theorem stamp2_0_130_156 : Run route2 (trace route2 (zeros core)) core list2_0_130_156 pay2_0_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_130_156
end
end Thomson.Prism.Route.Spin42.After67B
