import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_130_156 : List Nat := [prismNat% 48000000110130,prismNat% 48000000110131,prismNat% 48000000110132,prismNat% 48000000110133,prismNat% 48000000110134,prismNat% 48000000110135,prismNat% 48000000110136,prismNat% 48000000110137,prismNat% 48000000110138,prismNat% 48000000110139,prismNat% 48000000110140,prismNat% 48000000110141,prismNat% 48000000110142,prismNat% 48000000110143,prismNat% 48000000110144,prismNat% 48000000110145,prismNat% 48000000110146,prismNat% 48000000110147,prismNat% 48000000110148,prismNat% 48000000110149,prismNat% 48000000110150,prismNat% 48000000110151,prismNat% 48000000110152,prismNat% 48000000110153,prismNat% 48000000110154,prismNat% 48000000110155]
def pay1_3_130_156 : Int := Stream.word (prismNat% 48002031130156)
theorem stamp1_3_130_156 : Run route1 (trace route1 (zeros core)) core list1_3_130_156 pay1_3_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_130_156
end
end Thomson.Prism.Route.Spin42.Late
