import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_156_182 : List Nat := [prismNat% 64000000110156,prismNat% 64000000110157,prismNat% 64000000110158,prismNat% 64000000110159,prismNat% 64000000110160,prismNat% 64000000110161,prismNat% 64000000110162,prismNat% 64000000110163,prismNat% 64000000110164,prismNat% 64000000110165,prismNat% 64000000110166,prismNat% 64000000110167,prismNat% 64000000110168,prismNat% 64000000110169,prismNat% 64000000110170,prismNat% 64000000110171,prismNat% 64000000110172,prismNat% 64000000110173,prismNat% 64000000110174,prismNat% 64000000110175,prismNat% 64000000110176,prismNat% 64000000110177,prismNat% 64000000110178,prismNat% 64000000110179,prismNat% 64000000110180,prismNat% 64000000110181]
def pay0_3_156_182 : Int := Stream.word (prismNat% 64002030156182)
theorem stamp0_3_156_182 : Run route0 (trace route0 (zeros core)) core list0_3_156_182 pay0_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_156_182
end
end Thomson.Prism.Route.Spin42.After64
