import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_104_130 : List Nat := [prismNat% 42000000110104,prismNat% 42000000110105,prismNat% 42000000110106,prismNat% 42000000110107,prismNat% 42000000110108,prismNat% 42000000110109,prismNat% 42000000110110,prismNat% 42000000110111,prismNat% 42000000110112,prismNat% 42000000110113,prismNat% 42000000110114,prismNat% 42000000110115,prismNat% 42000000110116,prismNat% 42000000110117,prismNat% 42000000110118,prismNat% 42000000110119,prismNat% 42000000110120,prismNat% 42000000110121,prismNat% 42000000110122,prismNat% 42000000110123,prismNat% 42000000110124,prismNat% 42000000110125,prismNat% 42000000110126,prismNat% 42000000110127,prismNat% 42000000110128,prismNat% 42000000110129]
def pay2_3_104_130 : Int := Stream.word (prismNat% 42002032104130)
theorem stamp2_3_104_130 : Run route2 (trace route2 (zeros core)) core list2_3_104_130 pay2_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_104_130
end
end Thomson.Prism.Route.Spin42
