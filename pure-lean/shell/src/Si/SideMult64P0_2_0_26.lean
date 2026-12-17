import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_0_26 : List Nat := [prismNat% 64000000100000,prismNat% 64000000100001,prismNat% 64000000100002,prismNat% 64000000100003,prismNat% 64000000100004,prismNat% 64000000100005,prismNat% 64000000100006,prismNat% 64000000100007,prismNat% 64000000100008,prismNat% 64000000100009,prismNat% 64000000100010,prismNat% 64000000100011,prismNat% 64000000100012,prismNat% 64000000100013,prismNat% 64000000100014,prismNat% 64000000100015,prismNat% 64000000100016,prismNat% 64000000100017,prismNat% 64000000100018,prismNat% 64000000100019,prismNat% 64000000100020,prismNat% 64000000100021,prismNat% 64000000100022,prismNat% 64000000100023,prismNat% 64000000100024,prismNat% 64000000100025]
def pay0_2_0_26 : Int := Stream.word (prismNat% 64002020000026)
theorem stamp0_2_0_26 : Run route0 (trace route0 (zeros core)) core list0_2_0_26 pay0_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_0_26
end
end Thomson.Prism.Route.Spin42.After64
