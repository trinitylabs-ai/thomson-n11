import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_104_130 : List Nat := [prismNat% 48000000100104,prismNat% 48000000100105,prismNat% 48000000100106,prismNat% 48000000100107,prismNat% 48000000100108,prismNat% 48000000100109,prismNat% 48000000100110,prismNat% 48000000100111,prismNat% 48000000100112,prismNat% 48000000100113,prismNat% 48000000100114,prismNat% 48000000100115,prismNat% 48000000100116,prismNat% 48000000100117,prismNat% 48000000100118,prismNat% 48000000100119,prismNat% 48000000100120,prismNat% 48000000100121,prismNat% 48000000100122,prismNat% 48000000100123,prismNat% 48000000100124,prismNat% 48000000100125,prismNat% 48000000100126,prismNat% 48000000100127,prismNat% 48000000100128,prismNat% 48000000100129]
def pay0_2_104_130 : Int := Stream.word (prismNat% 48002020104130)
theorem stamp0_2_104_130 : Run route0 (trace route0 (zeros core)) core list0_2_104_130 pay0_2_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_104_130
end
end Thomson.Prism.Route.Spin42.Late
