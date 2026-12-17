import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_0_26 : List Nat := [prismNat% 67000000100000,prismNat% 67000000100001,prismNat% 67000000100002,prismNat% 67000000100003,prismNat% 67000000100004,prismNat% 67000000100005,prismNat% 67000000100006,prismNat% 67000000100007,prismNat% 67000000100008,prismNat% 67000000100009,prismNat% 67000000100010,prismNat% 67000000100011,prismNat% 67000000100012,prismNat% 67000000100013,prismNat% 67000000100014,prismNat% 67000000100015,prismNat% 67000000100016,prismNat% 67000000100017,prismNat% 67000000100018,prismNat% 67000000100019,prismNat% 67000000100020,prismNat% 67000000100021,prismNat% 67000000100022,prismNat% 67000000100023,prismNat% 67000000100024,prismNat% 67000000100025]
def pay0_2_0_26 : Int := Stream.word (prismNat% 67002020000026)
theorem stamp0_2_0_26 : Run route0 (trace route0 (zeros core)) core list0_2_0_26 pay0_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_0_26
end
end Thomson.Prism.Route.Spin42.After67
