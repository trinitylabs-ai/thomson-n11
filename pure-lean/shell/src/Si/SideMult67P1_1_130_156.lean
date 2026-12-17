import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_130_156 : List Nat := [prismNat% 67000000090130,prismNat% 67000000090131,prismNat% 67000000090132,prismNat% 67000000090133,prismNat% 67000000090134,prismNat% 67000000090135,prismNat% 67000000090136,prismNat% 67000000090137,prismNat% 67000000090138,prismNat% 67000000090139,prismNat% 67000000090140,prismNat% 67000000090141,prismNat% 67000000090142,prismNat% 67000000090143,prismNat% 67000000090144,prismNat% 67000000090145,prismNat% 67000000090146,prismNat% 67000000090147,prismNat% 67000000090148,prismNat% 67000000090149,prismNat% 67000000090150,prismNat% 67000000090151,prismNat% 67000000090152,prismNat% 67000000090153,prismNat% 67000000090154,prismNat% 67000000090155]
def pay1_1_130_156 : Int := Stream.word (prismNat% 67002011130156)
theorem stamp1_1_130_156 : Run route1 (trace route1 (zeros core)) core list1_1_130_156 pay1_1_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_130_156
end
end Thomson.Prism.Route.Spin42.After67
