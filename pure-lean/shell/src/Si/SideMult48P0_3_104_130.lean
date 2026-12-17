import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_104_130 : List Nat := [prismNat% 48000000110104,prismNat% 48000000110105,prismNat% 48000000110106,prismNat% 48000000110107,prismNat% 48000000110108,prismNat% 48000000110109,prismNat% 48000000110110,prismNat% 48000000110111,prismNat% 48000000110112,prismNat% 48000000110113,prismNat% 48000000110114,prismNat% 48000000110115,prismNat% 48000000110116,prismNat% 48000000110117,prismNat% 48000000110118,prismNat% 48000000110119,prismNat% 48000000110120,prismNat% 48000000110121,prismNat% 48000000110122,prismNat% 48000000110123,prismNat% 48000000110124,prismNat% 48000000110125,prismNat% 48000000110126,prismNat% 48000000110127,prismNat% 48000000110128,prismNat% 48000000110129]
def pay0_3_104_130 : Int := Stream.word (prismNat% 48002030104130)
theorem stamp0_3_104_130 : Run route0 (trace route0 (zeros core)) core list0_3_104_130 pay0_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_104_130
end
end Thomson.Prism.Route.Spin42.Late
