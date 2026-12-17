import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_156_182 : List Nat := [prismNat% 48000000080156,prismNat% 48000000080157,prismNat% 48000000080158,prismNat% 48000000080159,prismNat% 48000000080160,prismNat% 48000000080161,prismNat% 48000000080162,prismNat% 48000000080163,prismNat% 48000000080164,prismNat% 48000000080165,prismNat% 48000000080166,prismNat% 48000000080167,prismNat% 48000000080168,prismNat% 48000000080169,prismNat% 48000000080170,prismNat% 48000000080171,prismNat% 48000000080172,prismNat% 48000000080173,prismNat% 48000000080174,prismNat% 48000000080175,prismNat% 48000000080176,prismNat% 48000000080177,prismNat% 48000000080178,prismNat% 48000000080179,prismNat% 48000000080180,prismNat% 48000000080181]
def pay2_0_156_182 : Int := Stream.word (prismNat% 48002002156182)
theorem stamp2_0_156_182 : Run route2 (trace route2 (zeros core)) core list2_0_156_182 pay2_0_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_156_182
end
end Thomson.Prism.Route.Spin42.Late
