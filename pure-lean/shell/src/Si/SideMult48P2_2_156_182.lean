import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_156_182 : List Nat := [prismNat% 48000000100156,prismNat% 48000000100157,prismNat% 48000000100158,prismNat% 48000000100159,prismNat% 48000000100160,prismNat% 48000000100161,prismNat% 48000000100162,prismNat% 48000000100163,prismNat% 48000000100164,prismNat% 48000000100165,prismNat% 48000000100166,prismNat% 48000000100167,prismNat% 48000000100168,prismNat% 48000000100169,prismNat% 48000000100170,prismNat% 48000000100171,prismNat% 48000000100172,prismNat% 48000000100173,prismNat% 48000000100174,prismNat% 48000000100175,prismNat% 48000000100176,prismNat% 48000000100177,prismNat% 48000000100178,prismNat% 48000000100179,prismNat% 48000000100180,prismNat% 48000000100181]
def pay2_2_156_182 : Int := Stream.word (prismNat% 48002022156182)
theorem stamp2_2_156_182 : Run route2 (trace route2 (zeros core)) core list2_2_156_182 pay2_2_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_156_182
end
end Thomson.Prism.Route.Spin42.Late
