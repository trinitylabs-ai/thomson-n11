import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_130_156 : List Nat := [prismNat% 73000000140130,prismNat% 73000000140131,prismNat% 73000000140132,prismNat% 73000000140133,prismNat% 73000000140134,prismNat% 73000000140135,prismNat% 73000000140136,prismNat% 73000000140137,prismNat% 73000000140138,prismNat% 73000000140139,prismNat% 73000000140140,prismNat% 73000000140141,prismNat% 73000000140142,prismNat% 73000000140143,prismNat% 73000000140144,prismNat% 73000000140145,prismNat% 73000000140146,prismNat% 73000000140147,prismNat% 73000000140148,prismNat% 73000000140149,prismNat% 73000000140150,prismNat% 73000000140151,prismNat% 73000000140152,prismNat% 73000000140153,prismNat% 73000000140154,prismNat% 73000000140155]
def pay1_2_130_156 : Int := Stream.word (prismNat% 73003021130156)
theorem stamp1_2_130_156 : Run route1 (trace route1 (zeros core)) core list1_2_130_156 pay1_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_130_156
end
end Thomson.Prism.Route.Spin42.After73B
