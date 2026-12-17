import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_130_156 : List Nat := [prismNat% 67000000130130,prismNat% 67000000130131,prismNat% 67000000130132,prismNat% 67000000130133,prismNat% 67000000130134,prismNat% 67000000130135,prismNat% 67000000130136,prismNat% 67000000130137,prismNat% 67000000130138,prismNat% 67000000130139,prismNat% 67000000130140,prismNat% 67000000130141,prismNat% 67000000130142,prismNat% 67000000130143,prismNat% 67000000130144,prismNat% 67000000130145,prismNat% 67000000130146,prismNat% 67000000130147,prismNat% 67000000130148,prismNat% 67000000130149,prismNat% 67000000130150,prismNat% 67000000130151,prismNat% 67000000130152,prismNat% 67000000130153,prismNat% 67000000130154,prismNat% 67000000130155]
def pay1_1_130_156 : Int := Stream.word (prismNat% 67003011130156)
theorem stamp1_1_130_156 : Run route1 (trace route1 (zeros core)) core list1_1_130_156 pay1_1_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_130_156
end
end Thomson.Prism.Route.Spin42.After67B
