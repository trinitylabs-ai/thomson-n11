import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_104_130 : List Nat := [prismNat% 67000000110104,prismNat% 67000000110105,prismNat% 67000000110106,prismNat% 67000000110107,prismNat% 67000000110108,prismNat% 67000000110109,prismNat% 67000000110110,prismNat% 67000000110111,prismNat% 67000000110112,prismNat% 67000000110113,prismNat% 67000000110114,prismNat% 67000000110115,prismNat% 67000000110116,prismNat% 67000000110117,prismNat% 67000000110118,prismNat% 67000000110119,prismNat% 67000000110120,prismNat% 67000000110121,prismNat% 67000000110122,prismNat% 67000000110123,prismNat% 67000000110124,prismNat% 67000000110125,prismNat% 67000000110126,prismNat% 67000000110127,prismNat% 67000000110128,prismNat% 67000000110129]
def pay1_3_104_130 : Int := Stream.word (prismNat% 67002031104130)
theorem stamp1_3_104_130 : Run route1 (trace route1 (zeros core)) core list1_3_104_130 pay1_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_104_130
end
end Thomson.Prism.Route.Spin42.After67
