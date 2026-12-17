import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_104_130 : List Nat := [prismNat% 67000000120104,prismNat% 67000000120105,prismNat% 67000000120106,prismNat% 67000000120107,prismNat% 67000000120108,prismNat% 67000000120109,prismNat% 67000000120110,prismNat% 67000000120111,prismNat% 67000000120112,prismNat% 67000000120113,prismNat% 67000000120114,prismNat% 67000000120115,prismNat% 67000000120116,prismNat% 67000000120117,prismNat% 67000000120118,prismNat% 67000000120119,prismNat% 67000000120120,prismNat% 67000000120121,prismNat% 67000000120122,prismNat% 67000000120123,prismNat% 67000000120124,prismNat% 67000000120125,prismNat% 67000000120126,prismNat% 67000000120127,prismNat% 67000000120128,prismNat% 67000000120129]
def pay1_0_104_130 : Int := Stream.word (prismNat% 67003001104130)
theorem stamp1_0_104_130 : Run route1 (trace route1 (zeros core)) core list1_0_104_130 pay1_0_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_104_130
end
end Thomson.Prism.Route.Spin42.After67B
