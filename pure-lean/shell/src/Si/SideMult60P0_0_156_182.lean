import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_156_182 : List Nat := [prismNat% 60000000080156,prismNat% 60000000080157,prismNat% 60000000080158,prismNat% 60000000080159,prismNat% 60000000080160,prismNat% 60000000080161,prismNat% 60000000080162,prismNat% 60000000080163,prismNat% 60000000080164,prismNat% 60000000080165,prismNat% 60000000080166,prismNat% 60000000080167,prismNat% 60000000080168,prismNat% 60000000080169,prismNat% 60000000080170,prismNat% 60000000080171,prismNat% 60000000080172,prismNat% 60000000080173,prismNat% 60000000080174,prismNat% 60000000080175,prismNat% 60000000080176,prismNat% 60000000080177,prismNat% 60000000080178,prismNat% 60000000080179,prismNat% 60000000080180,prismNat% 60000000080181]
def pay0_0_156_182 : Int := Stream.word (prismNat% 60002000156182)
theorem stamp0_0_156_182 : Run route0 (trace route0 (zeros core)) core list0_0_156_182 pay0_0_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_156_182
end
end Thomson.Prism.Route.Spin42.After60
