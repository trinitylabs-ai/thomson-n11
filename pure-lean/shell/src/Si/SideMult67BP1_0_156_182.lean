import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_156_182 : List Nat := [prismNat% 67000000120156,prismNat% 67000000120157,prismNat% 67000000120158,prismNat% 67000000120159,prismNat% 67000000120160,prismNat% 67000000120161,prismNat% 67000000120162,prismNat% 67000000120163,prismNat% 67000000120164,prismNat% 67000000120165,prismNat% 67000000120166,prismNat% 67000000120167,prismNat% 67000000120168,prismNat% 67000000120169,prismNat% 67000000120170,prismNat% 67000000120171,prismNat% 67000000120172,prismNat% 67000000120173,prismNat% 67000000120174,prismNat% 67000000120175,prismNat% 67000000120176,prismNat% 67000000120177,prismNat% 67000000120178,prismNat% 67000000120179,prismNat% 67000000120180,prismNat% 67000000120181]
def pay1_0_156_182 : Int := Stream.word (prismNat% 67003001156182)
theorem stamp1_0_156_182 : Run route1 (trace route1 (zeros core)) core list1_0_156_182 pay1_0_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_156_182
end
end Thomson.Prism.Route.Spin42.After67B
