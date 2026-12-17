import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_130_156 : List Nat := [prismNat% 60000000080130,prismNat% 60000000080131,prismNat% 60000000080132,prismNat% 60000000080133,prismNat% 60000000080134,prismNat% 60000000080135,prismNat% 60000000080136,prismNat% 60000000080137,prismNat% 60000000080138,prismNat% 60000000080139,prismNat% 60000000080140,prismNat% 60000000080141,prismNat% 60000000080142,prismNat% 60000000080143,prismNat% 60000000080144,prismNat% 60000000080145,prismNat% 60000000080146,prismNat% 60000000080147,prismNat% 60000000080148,prismNat% 60000000080149,prismNat% 60000000080150,prismNat% 60000000080151,prismNat% 60000000080152,prismNat% 60000000080153,prismNat% 60000000080154,prismNat% 60000000080155]
def pay1_0_130_156 : Int := Stream.word (prismNat% 60002001130156)
theorem stamp1_0_130_156 : Run route1 (trace route1 (zeros core)) core list1_0_130_156 pay1_0_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_130_156
end
end Thomson.Prism.Route.Spin42.After60
