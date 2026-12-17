import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_104_130 : List Nat := [prismNat% 60000000110104,prismNat% 60000000110105,prismNat% 60000000110106,prismNat% 60000000110107,prismNat% 60000000110108,prismNat% 60000000110109,prismNat% 60000000110110,prismNat% 60000000110111,prismNat% 60000000110112,prismNat% 60000000110113,prismNat% 60000000110114,prismNat% 60000000110115,prismNat% 60000000110116,prismNat% 60000000110117,prismNat% 60000000110118,prismNat% 60000000110119,prismNat% 60000000110120,prismNat% 60000000110121,prismNat% 60000000110122,prismNat% 60000000110123,prismNat% 60000000110124,prismNat% 60000000110125,prismNat% 60000000110126,prismNat% 60000000110127,prismNat% 60000000110128,prismNat% 60000000110129]
def pay0_3_104_130 : Int := Stream.word (prismNat% 60002030104130)
theorem stamp0_3_104_130 : Run route0 (trace route0 (zeros core)) core list0_3_104_130 pay0_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_104_130
end
end Thomson.Prism.Route.Spin42.After60
