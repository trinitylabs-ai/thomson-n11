import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_156_182 : List Nat := [prismNat% 60000000110156,prismNat% 60000000110157,prismNat% 60000000110158,prismNat% 60000000110159,prismNat% 60000000110160,prismNat% 60000000110161,prismNat% 60000000110162,prismNat% 60000000110163,prismNat% 60000000110164,prismNat% 60000000110165,prismNat% 60000000110166,prismNat% 60000000110167,prismNat% 60000000110168,prismNat% 60000000110169,prismNat% 60000000110170,prismNat% 60000000110171,prismNat% 60000000110172,prismNat% 60000000110173,prismNat% 60000000110174,prismNat% 60000000110175,prismNat% 60000000110176,prismNat% 60000000110177,prismNat% 60000000110178,prismNat% 60000000110179,prismNat% 60000000110180,prismNat% 60000000110181]
def pay0_3_156_182 : Int := Stream.word (prismNat% 60002030156182)
theorem stamp0_3_156_182 : Run route0 (trace route0 (zeros core)) core list0_3_156_182 pay0_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_156_182
end
end Thomson.Prism.Route.Spin42.After60
