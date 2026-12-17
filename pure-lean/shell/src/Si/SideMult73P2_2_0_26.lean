import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_0_26 : List Nat := [prismNat% 73000000100000,prismNat% 73000000100001,prismNat% 73000000100002,prismNat% 73000000100003,prismNat% 73000000100004,prismNat% 73000000100005,prismNat% 73000000100006,prismNat% 73000000100007,prismNat% 73000000100008,prismNat% 73000000100009,prismNat% 73000000100010,prismNat% 73000000100011,prismNat% 73000000100012,prismNat% 73000000100013,prismNat% 73000000100014,prismNat% 73000000100015,prismNat% 73000000100016,prismNat% 73000000100017,prismNat% 73000000100018,prismNat% 73000000100019,prismNat% 73000000100020,prismNat% 73000000100021,prismNat% 73000000100022,prismNat% 73000000100023,prismNat% 73000000100024,prismNat% 73000000100025]
def pay2_2_0_26 : Int := Stream.word (prismNat% 73002022000026)
theorem stamp2_2_0_26 : Run route2 (trace route2 (zeros core)) core list2_2_0_26 pay2_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_0_26
end
end Thomson.Prism.Route.Spin42.After73
