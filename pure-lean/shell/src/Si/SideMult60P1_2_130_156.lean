import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_130_156 : List Nat := [prismNat% 60000000100130,prismNat% 60000000100131,prismNat% 60000000100132,prismNat% 60000000100133,prismNat% 60000000100134,prismNat% 60000000100135,prismNat% 60000000100136,prismNat% 60000000100137,prismNat% 60000000100138,prismNat% 60000000100139,prismNat% 60000000100140,prismNat% 60000000100141,prismNat% 60000000100142,prismNat% 60000000100143,prismNat% 60000000100144,prismNat% 60000000100145,prismNat% 60000000100146,prismNat% 60000000100147,prismNat% 60000000100148,prismNat% 60000000100149,prismNat% 60000000100150,prismNat% 60000000100151,prismNat% 60000000100152,prismNat% 60000000100153,prismNat% 60000000100154,prismNat% 60000000100155]
def pay1_2_130_156 : Int := Stream.word (prismNat% 60002021130156)
theorem stamp1_2_130_156 : Run route1 (trace route1 (zeros core)) core list1_2_130_156 pay1_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_130_156
end
end Thomson.Prism.Route.Spin42.After60
