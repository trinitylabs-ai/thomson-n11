import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_156_182 : List Nat := [prismNat% 60000000100156,prismNat% 60000000100157,prismNat% 60000000100158,prismNat% 60000000100159,prismNat% 60000000100160,prismNat% 60000000100161,prismNat% 60000000100162,prismNat% 60000000100163,prismNat% 60000000100164,prismNat% 60000000100165,prismNat% 60000000100166,prismNat% 60000000100167,prismNat% 60000000100168,prismNat% 60000000100169,prismNat% 60000000100170,prismNat% 60000000100171,prismNat% 60000000100172,prismNat% 60000000100173,prismNat% 60000000100174,prismNat% 60000000100175,prismNat% 60000000100176,prismNat% 60000000100177,prismNat% 60000000100178,prismNat% 60000000100179,prismNat% 60000000100180,prismNat% 60000000100181]
def pay1_2_156_182 : Int := Stream.word (prismNat% 60002021156182)
theorem stamp1_2_156_182 : Run route1 (trace route1 (zeros core)) core list1_2_156_182 pay1_2_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_156_182
end
end Thomson.Prism.Route.Spin42.After60
