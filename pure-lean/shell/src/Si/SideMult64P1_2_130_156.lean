import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_130_156 : List Nat := [prismNat% 64000000100130,prismNat% 64000000100131,prismNat% 64000000100132,prismNat% 64000000100133,prismNat% 64000000100134,prismNat% 64000000100135,prismNat% 64000000100136,prismNat% 64000000100137,prismNat% 64000000100138,prismNat% 64000000100139,prismNat% 64000000100140,prismNat% 64000000100141,prismNat% 64000000100142,prismNat% 64000000100143,prismNat% 64000000100144,prismNat% 64000000100145,prismNat% 64000000100146,prismNat% 64000000100147,prismNat% 64000000100148,prismNat% 64000000100149,prismNat% 64000000100150,prismNat% 64000000100151,prismNat% 64000000100152,prismNat% 64000000100153,prismNat% 64000000100154,prismNat% 64000000100155]
def pay1_2_130_156 : Int := Stream.word (prismNat% 64002021130156)
theorem stamp1_2_130_156 : Run route1 (trace route1 (zeros core)) core list1_2_130_156 pay1_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_130_156
end
end Thomson.Prism.Route.Spin42.After64
