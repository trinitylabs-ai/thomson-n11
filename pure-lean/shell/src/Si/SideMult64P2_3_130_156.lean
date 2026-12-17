import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_130_156 : List Nat := [prismNat% 64000000110130,prismNat% 64000000110131,prismNat% 64000000110132,prismNat% 64000000110133,prismNat% 64000000110134,prismNat% 64000000110135,prismNat% 64000000110136,prismNat% 64000000110137,prismNat% 64000000110138,prismNat% 64000000110139,prismNat% 64000000110140,prismNat% 64000000110141,prismNat% 64000000110142,prismNat% 64000000110143,prismNat% 64000000110144,prismNat% 64000000110145,prismNat% 64000000110146,prismNat% 64000000110147,prismNat% 64000000110148,prismNat% 64000000110149,prismNat% 64000000110150,prismNat% 64000000110151,prismNat% 64000000110152,prismNat% 64000000110153,prismNat% 64000000110154,prismNat% 64000000110155]
def pay2_3_130_156 : Int := Stream.word (prismNat% 64002032130156)
theorem stamp2_3_130_156 : Run route2 (trace route2 (zeros core)) core list2_3_130_156 pay2_3_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_130_156
end
end Thomson.Prism.Route.Spin42.After64
