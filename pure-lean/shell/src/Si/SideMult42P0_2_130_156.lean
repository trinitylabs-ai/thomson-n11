import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_130_156 : List Nat := [prismNat% 42000000100130,prismNat% 42000000100131,prismNat% 42000000100132,prismNat% 42000000100133,prismNat% 42000000100134,prismNat% 42000000100135,prismNat% 42000000100136,prismNat% 42000000100137,prismNat% 42000000100138,prismNat% 42000000100139,prismNat% 42000000100140,prismNat% 42000000100141,prismNat% 42000000100142,prismNat% 42000000100143,prismNat% 42000000100144,prismNat% 42000000100145,prismNat% 42000000100146,prismNat% 42000000100147,prismNat% 42000000100148,prismNat% 42000000100149,prismNat% 42000000100150,prismNat% 42000000100151,prismNat% 42000000100152,prismNat% 42000000100153,prismNat% 42000000100154,prismNat% 42000000100155]
def pay0_2_130_156 : Int := Stream.word (prismNat% 42002020130156)
theorem stamp0_2_130_156 : Run route0 (trace route0 (zeros core)) core list0_2_130_156 pay0_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_130_156
end
end Thomson.Prism.Route.Spin42
