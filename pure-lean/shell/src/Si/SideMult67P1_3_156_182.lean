import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_156_182 : List Nat := [prismNat% 67000000110156,prismNat% 67000000110157,prismNat% 67000000110158,prismNat% 67000000110159,prismNat% 67000000110160,prismNat% 67000000110161,prismNat% 67000000110162,prismNat% 67000000110163,prismNat% 67000000110164,prismNat% 67000000110165,prismNat% 67000000110166,prismNat% 67000000110167,prismNat% 67000000110168,prismNat% 67000000110169,prismNat% 67000000110170,prismNat% 67000000110171,prismNat% 67000000110172,prismNat% 67000000110173,prismNat% 67000000110174,prismNat% 67000000110175,prismNat% 67000000110176,prismNat% 67000000110177,prismNat% 67000000110178,prismNat% 67000000110179,prismNat% 67000000110180,prismNat% 67000000110181]
def pay1_3_156_182 : Int := Stream.word (prismNat% 67002031156182)
theorem stamp1_3_156_182 : Run route1 (trace route1 (zeros core)) core list1_3_156_182 pay1_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_156_182
end
end Thomson.Prism.Route.Spin42.After67
