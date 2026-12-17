import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_104_130 : List Nat := [prismNat% 48000000090104,prismNat% 48000000090105,prismNat% 48000000090106,prismNat% 48000000090107,prismNat% 48000000090108,prismNat% 48000000090109,prismNat% 48000000090110,prismNat% 48000000090111,prismNat% 48000000090112,prismNat% 48000000090113,prismNat% 48000000090114,prismNat% 48000000090115,prismNat% 48000000090116,prismNat% 48000000090117,prismNat% 48000000090118,prismNat% 48000000090119,prismNat% 48000000090120,prismNat% 48000000090121,prismNat% 48000000090122,prismNat% 48000000090123,prismNat% 48000000090124,prismNat% 48000000090125,prismNat% 48000000090126,prismNat% 48000000090127,prismNat% 48000000090128,prismNat% 48000000090129]
def pay2_1_104_130 : Int := Stream.word (prismNat% 48002012104130)
theorem stamp2_1_104_130 : Run route2 (trace route2 (zeros core)) core list2_1_104_130 pay2_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_104_130
end
end Thomson.Prism.Route.Spin42.Late
