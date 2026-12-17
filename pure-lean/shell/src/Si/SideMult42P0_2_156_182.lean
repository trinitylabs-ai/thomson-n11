import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_156_182 : List Nat := [prismNat% 42000000100156,prismNat% 42000000100157,prismNat% 42000000100158,prismNat% 42000000100159,prismNat% 42000000100160,prismNat% 42000000100161,prismNat% 42000000100162,prismNat% 42000000100163,prismNat% 42000000100164,prismNat% 42000000100165,prismNat% 42000000100166,prismNat% 42000000100167,prismNat% 42000000100168,prismNat% 42000000100169,prismNat% 42000000100170,prismNat% 42000000100171,prismNat% 42000000100172,prismNat% 42000000100173,prismNat% 42000000100174,prismNat% 42000000100175,prismNat% 42000000100176,prismNat% 42000000100177,prismNat% 42000000100178,prismNat% 42000000100179,prismNat% 42000000100180,prismNat% 42000000100181]
def pay0_2_156_182 : Int := Stream.word (prismNat% 42002020156182)
theorem stamp0_2_156_182 : Run route0 (trace route0 (zeros core)) core list0_2_156_182 pay0_2_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_156_182
end
end Thomson.Prism.Route.Spin42
