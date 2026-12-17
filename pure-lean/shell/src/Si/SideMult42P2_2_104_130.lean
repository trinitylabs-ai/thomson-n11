import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_104_130 : List Nat := [prismNat% 42000000100104,prismNat% 42000000100105,prismNat% 42000000100106,prismNat% 42000000100107,prismNat% 42000000100108,prismNat% 42000000100109,prismNat% 42000000100110,prismNat% 42000000100111,prismNat% 42000000100112,prismNat% 42000000100113,prismNat% 42000000100114,prismNat% 42000000100115,prismNat% 42000000100116,prismNat% 42000000100117,prismNat% 42000000100118,prismNat% 42000000100119,prismNat% 42000000100120,prismNat% 42000000100121,prismNat% 42000000100122,prismNat% 42000000100123,prismNat% 42000000100124,prismNat% 42000000100125,prismNat% 42000000100126,prismNat% 42000000100127,prismNat% 42000000100128,prismNat% 42000000100129]
def pay2_2_104_130 : Int := Stream.word (prismNat% 42002022104130)
theorem stamp2_2_104_130 : Run route2 (trace route2 (zeros core)) core list2_2_104_130 pay2_2_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_104_130
end
end Thomson.Prism.Route.Spin42
