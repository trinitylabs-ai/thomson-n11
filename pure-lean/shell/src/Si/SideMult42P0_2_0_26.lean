import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_0_26 : List Nat := [prismNat% 42000000100000,prismNat% 42000000100001,prismNat% 42000000100002,prismNat% 42000000100003,prismNat% 42000000100004,prismNat% 42000000100005,prismNat% 42000000100006,prismNat% 42000000100007,prismNat% 42000000100008,prismNat% 42000000100009,prismNat% 42000000100010,prismNat% 42000000100011,prismNat% 42000000100012,prismNat% 42000000100013,prismNat% 42000000100014,prismNat% 42000000100015,prismNat% 42000000100016,prismNat% 42000000100017,prismNat% 42000000100018,prismNat% 42000000100019,prismNat% 42000000100020,prismNat% 42000000100021,prismNat% 42000000100022,prismNat% 42000000100023,prismNat% 42000000100024,prismNat% 42000000100025]
def pay0_2_0_26 : Int := Stream.word (prismNat% 42002020000026)
theorem stamp0_2_0_26 : Run route0 (trace route0 (zeros core)) core list0_2_0_26 pay0_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_0_26
end
end Thomson.Prism.Route.Spin42
