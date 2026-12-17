import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_156_182 : List Nat := [prismNat% 42000000110156,prismNat% 42000000110157,prismNat% 42000000110158,prismNat% 42000000110159,prismNat% 42000000110160,prismNat% 42000000110161,prismNat% 42000000110162,prismNat% 42000000110163,prismNat% 42000000110164,prismNat% 42000000110165,prismNat% 42000000110166,prismNat% 42000000110167,prismNat% 42000000110168,prismNat% 42000000110169,prismNat% 42000000110170,prismNat% 42000000110171,prismNat% 42000000110172,prismNat% 42000000110173,prismNat% 42000000110174,prismNat% 42000000110175,prismNat% 42000000110176,prismNat% 42000000110177,prismNat% 42000000110178,prismNat% 42000000110179,prismNat% 42000000110180,prismNat% 42000000110181]
def pay2_3_156_182 : Int := Stream.word (prismNat% 42002032156182)
theorem stamp2_3_156_182 : Run route2 (trace route2 (zeros core)) core list2_3_156_182 pay2_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_156_182
end
end Thomson.Prism.Route.Spin42
