import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_130_156 : List Nat := [prismNat% 67000000140130,prismNat% 67000000140131,prismNat% 67000000140132,prismNat% 67000000140133,prismNat% 67000000140134,prismNat% 67000000140135,prismNat% 67000000140136,prismNat% 67000000140137,prismNat% 67000000140138,prismNat% 67000000140139,prismNat% 67000000140140,prismNat% 67000000140141,prismNat% 67000000140142,prismNat% 67000000140143,prismNat% 67000000140144,prismNat% 67000000140145,prismNat% 67000000140146,prismNat% 67000000140147,prismNat% 67000000140148,prismNat% 67000000140149,prismNat% 67000000140150,prismNat% 67000000140151,prismNat% 67000000140152,prismNat% 67000000140153,prismNat% 67000000140154,prismNat% 67000000140155]
def pay0_2_130_156 : Int := Stream.word (prismNat% 67003020130156)
theorem stamp0_2_130_156 : Run route0 (trace route0 (zeros core)) core list0_2_130_156 pay0_2_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_130_156
end
end Thomson.Prism.Route.Spin42.After67B
