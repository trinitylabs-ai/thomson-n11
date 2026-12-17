import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_130_156 : List Nat := [prismNat% 48000000090130,prismNat% 48000000090131,prismNat% 48000000090132,prismNat% 48000000090133,prismNat% 48000000090134,prismNat% 48000000090135,prismNat% 48000000090136,prismNat% 48000000090137,prismNat% 48000000090138,prismNat% 48000000090139,prismNat% 48000000090140,prismNat% 48000000090141,prismNat% 48000000090142,prismNat% 48000000090143,prismNat% 48000000090144,prismNat% 48000000090145,prismNat% 48000000090146,prismNat% 48000000090147,prismNat% 48000000090148,prismNat% 48000000090149,prismNat% 48000000090150,prismNat% 48000000090151,prismNat% 48000000090152,prismNat% 48000000090153,prismNat% 48000000090154,prismNat% 48000000090155]
def pay2_1_130_156 : Int := Stream.word (prismNat% 48002012130156)
theorem stamp2_1_130_156 : Run route2 (trace route2 (zeros core)) core list2_1_130_156 pay2_1_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_130_156
end
end Thomson.Prism.Route.Spin42.Late
