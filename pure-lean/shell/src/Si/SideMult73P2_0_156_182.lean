import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_156_182 : List Nat := [prismNat% 73000000080156,prismNat% 73000000080157,prismNat% 73000000080158,prismNat% 73000000080159,prismNat% 73000000080160,prismNat% 73000000080161,prismNat% 73000000080162,prismNat% 73000000080163,prismNat% 73000000080164,prismNat% 73000000080165,prismNat% 73000000080166,prismNat% 73000000080167,prismNat% 73000000080168,prismNat% 73000000080169,prismNat% 73000000080170,prismNat% 73000000080171,prismNat% 73000000080172,prismNat% 73000000080173,prismNat% 73000000080174,prismNat% 73000000080175,prismNat% 73000000080176,prismNat% 73000000080177,prismNat% 73000000080178,prismNat% 73000000080179,prismNat% 73000000080180,prismNat% 73000000080181]
def pay2_0_156_182 : Int := Stream.word (prismNat% 73002002156182)
theorem stamp2_0_156_182 : Run route2 (trace route2 (zeros core)) core list2_0_156_182 pay2_0_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_156_182
end
end Thomson.Prism.Route.Spin42.After73
