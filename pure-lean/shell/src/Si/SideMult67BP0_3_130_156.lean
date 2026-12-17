import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_130_156 : List Nat := [prismNat% 67000000150130,prismNat% 67000000150131,prismNat% 67000000150132,prismNat% 67000000150133,prismNat% 67000000150134,prismNat% 67000000150135,prismNat% 67000000150136,prismNat% 67000000150137,prismNat% 67000000150138,prismNat% 67000000150139,prismNat% 67000000150140,prismNat% 67000000150141,prismNat% 67000000150142,prismNat% 67000000150143,prismNat% 67000000150144,prismNat% 67000000150145,prismNat% 67000000150146,prismNat% 67000000150147,prismNat% 67000000150148,prismNat% 67000000150149,prismNat% 67000000150150,prismNat% 67000000150151,prismNat% 67000000150152,prismNat% 67000000150153,prismNat% 67000000150154,prismNat% 67000000150155]
def pay0_3_130_156 : Int := Stream.word (prismNat% 67003030130156)
theorem stamp0_3_130_156 : Run route0 (trace route0 (zeros core)) core list0_3_130_156 pay0_3_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_130_156
end
end Thomson.Prism.Route.Spin42.After67B
