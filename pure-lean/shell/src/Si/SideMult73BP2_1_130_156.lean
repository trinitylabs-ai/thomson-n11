import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_130_156 : List Nat := [prismNat% 73000000130130,prismNat% 73000000130131,prismNat% 73000000130132,prismNat% 73000000130133,prismNat% 73000000130134,prismNat% 73000000130135,prismNat% 73000000130136,prismNat% 73000000130137,prismNat% 73000000130138,prismNat% 73000000130139,prismNat% 73000000130140,prismNat% 73000000130141,prismNat% 73000000130142,prismNat% 73000000130143,prismNat% 73000000130144,prismNat% 73000000130145,prismNat% 73000000130146,prismNat% 73000000130147,prismNat% 73000000130148,prismNat% 73000000130149,prismNat% 73000000130150,prismNat% 73000000130151,prismNat% 73000000130152,prismNat% 73000000130153,prismNat% 73000000130154,prismNat% 73000000130155]
def pay2_1_130_156 : Int := Stream.word (prismNat% 73003012130156)
theorem stamp2_1_130_156 : Run route2 (trace route2 (zeros core)) core list2_1_130_156 pay2_1_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_130_156
end
end Thomson.Prism.Route.Spin42.After73B
