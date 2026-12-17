import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_156_182 : List Nat := [prismNat% 67000000130156,prismNat% 67000000130157,prismNat% 67000000130158,prismNat% 67000000130159,prismNat% 67000000130160,prismNat% 67000000130161,prismNat% 67000000130162,prismNat% 67000000130163,prismNat% 67000000130164,prismNat% 67000000130165,prismNat% 67000000130166,prismNat% 67000000130167,prismNat% 67000000130168,prismNat% 67000000130169,prismNat% 67000000130170,prismNat% 67000000130171,prismNat% 67000000130172,prismNat% 67000000130173,prismNat% 67000000130174,prismNat% 67000000130175,prismNat% 67000000130176,prismNat% 67000000130177,prismNat% 67000000130178,prismNat% 67000000130179,prismNat% 67000000130180,prismNat% 67000000130181]
def pay2_1_156_182 : Int := Stream.word (prismNat% 67003012156182)
theorem stamp2_1_156_182 : Run route2 (trace route2 (zeros core)) core list2_1_156_182 pay2_1_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_156_182
end
end Thomson.Prism.Route.Spin42.After67B
