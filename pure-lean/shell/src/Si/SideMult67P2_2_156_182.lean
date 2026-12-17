import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_156_182 : List Nat := [prismNat% 67000000100156,prismNat% 67000000100157,prismNat% 67000000100158,prismNat% 67000000100159,prismNat% 67000000100160,prismNat% 67000000100161,prismNat% 67000000100162,prismNat% 67000000100163,prismNat% 67000000100164,prismNat% 67000000100165,prismNat% 67000000100166,prismNat% 67000000100167,prismNat% 67000000100168,prismNat% 67000000100169,prismNat% 67000000100170,prismNat% 67000000100171,prismNat% 67000000100172,prismNat% 67000000100173,prismNat% 67000000100174,prismNat% 67000000100175,prismNat% 67000000100176,prismNat% 67000000100177,prismNat% 67000000100178,prismNat% 67000000100179,prismNat% 67000000100180,prismNat% 67000000100181]
def pay2_2_156_182 : Int := Stream.word (prismNat% 67002022156182)
theorem stamp2_2_156_182 : Run route2 (trace route2 (zeros core)) core list2_2_156_182 pay2_2_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_156_182
end
end Thomson.Prism.Route.Spin42.After67
