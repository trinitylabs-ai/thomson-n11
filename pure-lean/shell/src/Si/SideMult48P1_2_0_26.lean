import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_0_26 : List Nat := [prismNat% 48000000100000,prismNat% 48000000100001,prismNat% 48000000100002,prismNat% 48000000100003,prismNat% 48000000100004,prismNat% 48000000100005,prismNat% 48000000100006,prismNat% 48000000100007,prismNat% 48000000100008,prismNat% 48000000100009,prismNat% 48000000100010,prismNat% 48000000100011,prismNat% 48000000100012,prismNat% 48000000100013,prismNat% 48000000100014,prismNat% 48000000100015,prismNat% 48000000100016,prismNat% 48000000100017,prismNat% 48000000100018,prismNat% 48000000100019,prismNat% 48000000100020,prismNat% 48000000100021,prismNat% 48000000100022,prismNat% 48000000100023,prismNat% 48000000100024,prismNat% 48000000100025]
def pay1_2_0_26 : Int := Stream.word (prismNat% 48002021000026)
theorem stamp1_2_0_26 : Run route1 (trace route1 (zeros core)) core list1_2_0_26 pay1_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_0_26
end
end Thomson.Prism.Route.Spin42.Late
