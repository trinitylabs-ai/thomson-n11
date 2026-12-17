import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_156_182 : List Nat := [prismNat% 48000000110156,prismNat% 48000000110157,prismNat% 48000000110158,prismNat% 48000000110159,prismNat% 48000000110160,prismNat% 48000000110161,prismNat% 48000000110162,prismNat% 48000000110163,prismNat% 48000000110164,prismNat% 48000000110165,prismNat% 48000000110166,prismNat% 48000000110167,prismNat% 48000000110168,prismNat% 48000000110169,prismNat% 48000000110170,prismNat% 48000000110171,prismNat% 48000000110172,prismNat% 48000000110173,prismNat% 48000000110174,prismNat% 48000000110175,prismNat% 48000000110176,prismNat% 48000000110177,prismNat% 48000000110178,prismNat% 48000000110179,prismNat% 48000000110180,prismNat% 48000000110181]
def pay1_3_156_182 : Int := Stream.word (prismNat% 48002031156182)
theorem stamp1_3_156_182 : Run route1 (trace route1 (zeros core)) core list1_3_156_182 pay1_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_156_182
end
end Thomson.Prism.Route.Spin42.Late
