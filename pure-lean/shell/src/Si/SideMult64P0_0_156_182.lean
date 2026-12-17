import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_156_182 : List Nat := [prismNat% 64000000080156,prismNat% 64000000080157,prismNat% 64000000080158,prismNat% 64000000080159,prismNat% 64000000080160,prismNat% 64000000080161,prismNat% 64000000080162,prismNat% 64000000080163,prismNat% 64000000080164,prismNat% 64000000080165,prismNat% 64000000080166,prismNat% 64000000080167,prismNat% 64000000080168,prismNat% 64000000080169,prismNat% 64000000080170,prismNat% 64000000080171,prismNat% 64000000080172,prismNat% 64000000080173,prismNat% 64000000080174,prismNat% 64000000080175,prismNat% 64000000080176,prismNat% 64000000080177,prismNat% 64000000080178,prismNat% 64000000080179,prismNat% 64000000080180,prismNat% 64000000080181]
def pay0_0_156_182 : Int := Stream.word (prismNat% 64002000156182)
theorem stamp0_0_156_182 : Run route0 (trace route0 (zeros core)) core list0_0_156_182 pay0_0_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_156_182
end
end Thomson.Prism.Route.Spin42.After64
