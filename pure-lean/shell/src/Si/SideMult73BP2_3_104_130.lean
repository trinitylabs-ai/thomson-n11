import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_104_130 : List Nat := [prismNat% 73000000150104,prismNat% 73000000150105,prismNat% 73000000150106,prismNat% 73000000150107,prismNat% 73000000150108,prismNat% 73000000150109,prismNat% 73000000150110,prismNat% 73000000150111,prismNat% 73000000150112,prismNat% 73000000150113,prismNat% 73000000150114,prismNat% 73000000150115,prismNat% 73000000150116,prismNat% 73000000150117,prismNat% 73000000150118,prismNat% 73000000150119,prismNat% 73000000150120,prismNat% 73000000150121,prismNat% 73000000150122,prismNat% 73000000150123,prismNat% 73000000150124,prismNat% 73000000150125,prismNat% 73000000150126,prismNat% 73000000150127,prismNat% 73000000150128,prismNat% 73000000150129]
def pay2_3_104_130 : Int := Stream.word (prismNat% 73003032104130)
theorem stamp2_3_104_130 : Run route2 (trace route2 (zeros core)) core list2_3_104_130 pay2_3_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_104_130
end
end Thomson.Prism.Route.Spin42.After73B
