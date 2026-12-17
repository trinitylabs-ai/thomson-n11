import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_130_156 : List Nat := [prismNat% 42000000110130,prismNat% 42000000110131,prismNat% 42000000110132,prismNat% 42000000110133,prismNat% 42000000110134,prismNat% 42000000110135,prismNat% 42000000110136,prismNat% 42000000110137,prismNat% 42000000110138,prismNat% 42000000110139,prismNat% 42000000110140,prismNat% 42000000110141,prismNat% 42000000110142,prismNat% 42000000110143,prismNat% 42000000110144,prismNat% 42000000110145,prismNat% 42000000110146,prismNat% 42000000110147,prismNat% 42000000110148,prismNat% 42000000110149,prismNat% 42000000110150,prismNat% 42000000110151,prismNat% 42000000110152,prismNat% 42000000110153,prismNat% 42000000110154,prismNat% 42000000110155]
def pay2_3_130_156 : Int := Stream.word (prismNat% 42002032130156)
theorem stamp2_3_130_156 : Run route2 (trace route2 (zeros core)) core list2_3_130_156 pay2_3_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_130_156
end
end Thomson.Prism.Route.Spin42
