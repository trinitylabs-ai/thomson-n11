import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_130_156 : List Nat := [prismNat% 73000000100130,prismNat% 73000000100131,prismNat% 73000000100132,prismNat% 73000000100133,prismNat% 73000000100134,prismNat% 73000000100135,prismNat% 73000000100136,prismNat% 73000000100137,prismNat% 73000000100138,prismNat% 73000000100139,prismNat% 73000000100140,prismNat% 73000000100141,prismNat% 73000000100142,prismNat% 73000000100143,prismNat% 73000000100144,prismNat% 73000000100145,prismNat% 73000000100146,prismNat% 73000000100147,prismNat% 73000000100148,prismNat% 73000000100149,prismNat% 73000000100150,prismNat% 73000000100151,prismNat% 73000000100152,prismNat% 73000000100153,prismNat% 73000000100154,prismNat% 73000000100155]
def pay2_2_130_156 : Int := Stream.word (prismNat% 73002022130156)
theorem stamp2_2_130_156 : Run route2 (trace route2 (zeros core)) core list2_2_130_156 pay2_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_130_156
end
end Thomson.Prism.Route.Spin42.After73
