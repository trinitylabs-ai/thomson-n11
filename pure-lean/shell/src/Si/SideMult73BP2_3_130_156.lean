import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_130_156 : List Nat := [prismNat% 73000000150130,prismNat% 73000000150131,prismNat% 73000000150132,prismNat% 73000000150133,prismNat% 73000000150134,prismNat% 73000000150135,prismNat% 73000000150136,prismNat% 73000000150137,prismNat% 73000000150138,prismNat% 73000000150139,prismNat% 73000000150140,prismNat% 73000000150141,prismNat% 73000000150142,prismNat% 73000000150143,prismNat% 73000000150144,prismNat% 73000000150145,prismNat% 73000000150146,prismNat% 73000000150147,prismNat% 73000000150148,prismNat% 73000000150149,prismNat% 73000000150150,prismNat% 73000000150151,prismNat% 73000000150152,prismNat% 73000000150153,prismNat% 73000000150154,prismNat% 73000000150155]
def pay2_3_130_156 : Int := Stream.word (prismNat% 73003032130156)
theorem stamp2_3_130_156 : Run route2 (trace route2 (zeros core)) core list2_3_130_156 pay2_3_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_130_156
end
end Thomson.Prism.Route.Spin42.After73B
