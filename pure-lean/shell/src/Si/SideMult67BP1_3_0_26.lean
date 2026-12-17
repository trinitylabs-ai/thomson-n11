import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_0_26 : List Nat := [prismNat% 67000000150000,prismNat% 67000000150001,prismNat% 67000000150002,prismNat% 67000000150003,prismNat% 67000000150004,prismNat% 67000000150005,prismNat% 67000000150006,prismNat% 67000000150007,prismNat% 67000000150008,prismNat% 67000000150009,prismNat% 67000000150010,prismNat% 67000000150011,prismNat% 67000000150012,prismNat% 67000000150013,prismNat% 67000000150014,prismNat% 67000000150015,prismNat% 67000000150016,prismNat% 67000000150017,prismNat% 67000000150018,prismNat% 67000000150019,prismNat% 67000000150020,prismNat% 67000000150021,prismNat% 67000000150022,prismNat% 67000000150023,prismNat% 67000000150024,prismNat% 67000000150025]
def pay1_3_0_26 : Int := Stream.word (prismNat% 67003031000026)
theorem stamp1_3_0_26 : Run route1 (trace route1 (zeros core)) core list1_3_0_26 pay1_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_0_26
end
end Thomson.Prism.Route.Spin42.After67B
