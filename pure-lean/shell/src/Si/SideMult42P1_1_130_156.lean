import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_130_156 : List Nat := [prismNat% 42000000090130,prismNat% 42000000090131,prismNat% 42000000090132,prismNat% 42000000090133,prismNat% 42000000090134,prismNat% 42000000090135,prismNat% 42000000090136,prismNat% 42000000090137,prismNat% 42000000090138,prismNat% 42000000090139,prismNat% 42000000090140,prismNat% 42000000090141,prismNat% 42000000090142,prismNat% 42000000090143,prismNat% 42000000090144,prismNat% 42000000090145,prismNat% 42000000090146,prismNat% 42000000090147,prismNat% 42000000090148,prismNat% 42000000090149,prismNat% 42000000090150,prismNat% 42000000090151,prismNat% 42000000090152,prismNat% 42000000090153,prismNat% 42000000090154,prismNat% 42000000090155]
def pay1_1_130_156 : Int := Stream.word (prismNat% 42002011130156)
theorem stamp1_1_130_156 : Run route1 (trace route1 (zeros core)) core list1_1_130_156 pay1_1_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_130_156
end
end Thomson.Prism.Route.Spin42
