import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_130_156 : List Nat := [prismNat% 67000000080130,prismNat% 67000000080131,prismNat% 67000000080132,prismNat% 67000000080133,prismNat% 67000000080134,prismNat% 67000000080135,prismNat% 67000000080136,prismNat% 67000000080137,prismNat% 67000000080138,prismNat% 67000000080139,prismNat% 67000000080140,prismNat% 67000000080141,prismNat% 67000000080142,prismNat% 67000000080143,prismNat% 67000000080144,prismNat% 67000000080145,prismNat% 67000000080146,prismNat% 67000000080147,prismNat% 67000000080148,prismNat% 67000000080149,prismNat% 67000000080150,prismNat% 67000000080151,prismNat% 67000000080152,prismNat% 67000000080153,prismNat% 67000000080154,prismNat% 67000000080155]
def pay0_0_130_156 : Int := Stream.word (prismNat% 67002000130156)
theorem stamp0_0_130_156 : Run route0 (trace route0 (zeros core)) core list0_0_130_156 pay0_0_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_130_156
end
end Thomson.Prism.Route.Spin42.After67
