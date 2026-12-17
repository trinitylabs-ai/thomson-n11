import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_104_130 : List Nat := [prismNat% 60000000100104,prismNat% 60000000100105,prismNat% 60000000100106,prismNat% 60000000100107,prismNat% 60000000100108,prismNat% 60000000100109,prismNat% 60000000100110,prismNat% 60000000100111,prismNat% 60000000100112,prismNat% 60000000100113,prismNat% 60000000100114,prismNat% 60000000100115,prismNat% 60000000100116,prismNat% 60000000100117,prismNat% 60000000100118,prismNat% 60000000100119,prismNat% 60000000100120,prismNat% 60000000100121,prismNat% 60000000100122,prismNat% 60000000100123,prismNat% 60000000100124,prismNat% 60000000100125,prismNat% 60000000100126,prismNat% 60000000100127,prismNat% 60000000100128,prismNat% 60000000100129]
def pay2_2_104_130 : Int := Stream.word (prismNat% 60002022104130)
theorem stamp2_2_104_130 : Run route2 (trace route2 (zeros core)) core list2_2_104_130 pay2_2_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_104_130
end
end Thomson.Prism.Route.Spin42.After60
