import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_104_130 : List Nat := [prismNat% 67000000150104,prismNat% 67000000150105,prismNat% 67000000150106,prismNat% 67000000150107,prismNat% 67000000150108,prismNat% 67000000150109,prismNat% 67000000150110,prismNat% 67000000150111,prismNat% 67000000150112,prismNat% 67000000150113,prismNat% 67000000150114,prismNat% 67000000150115,prismNat% 67000000150116,prismNat% 67000000150117,prismNat% 67000000150118,prismNat% 67000000150119,prismNat% 67000000150120,prismNat% 67000000150121,prismNat% 67000000150122,prismNat% 67000000150123,prismNat% 67000000150124,prismNat% 67000000150125,prismNat% 67000000150126,prismNat% 67000000150127,prismNat% 67000000150128,prismNat% 67000000150129]
def pay2_3_104_130 : Int := Stream.word (prismNat% 67003032104130)
theorem stamp2_3_104_130 : Run route2 (trace route2 (zeros core)) core list2_3_104_130 pay2_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_104_130
end
end Thomson.Prism.Route.Spin42.After67B
