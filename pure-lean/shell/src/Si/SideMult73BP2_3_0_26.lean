import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_0_26 : List Nat := [prismNat% 73000000150000,prismNat% 73000000150001,prismNat% 73000000150002,prismNat% 73000000150003,prismNat% 73000000150004,prismNat% 73000000150005,prismNat% 73000000150006,prismNat% 73000000150007,prismNat% 73000000150008,prismNat% 73000000150009,prismNat% 73000000150010,prismNat% 73000000150011,prismNat% 73000000150012,prismNat% 73000000150013,prismNat% 73000000150014,prismNat% 73000000150015,prismNat% 73000000150016,prismNat% 73000000150017,prismNat% 73000000150018,prismNat% 73000000150019,prismNat% 73000000150020,prismNat% 73000000150021,prismNat% 73000000150022,prismNat% 73000000150023,prismNat% 73000000150024,prismNat% 73000000150025]
def pay2_3_0_26 : Int := Stream.word (prismNat% 73003032000026)
theorem stamp2_3_0_26 : Run route2 (trace route2 (zeros core)) core list2_3_0_26 pay2_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_0_26
end
end Thomson.Prism.Route.Spin42.After73B
