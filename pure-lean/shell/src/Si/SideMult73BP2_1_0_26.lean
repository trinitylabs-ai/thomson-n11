import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_0_26 : List Nat := [prismNat% 73000000130000,prismNat% 73000000130001,prismNat% 73000000130002,prismNat% 73000000130003,prismNat% 73000000130004,prismNat% 73000000130005,prismNat% 73000000130006,prismNat% 73000000130007,prismNat% 73000000130008,prismNat% 73000000130009,prismNat% 73000000130010,prismNat% 73000000130011,prismNat% 73000000130012,prismNat% 73000000130013,prismNat% 73000000130014,prismNat% 73000000130015,prismNat% 73000000130016,prismNat% 73000000130017,prismNat% 73000000130018,prismNat% 73000000130019,prismNat% 73000000130020,prismNat% 73000000130021,prismNat% 73000000130022,prismNat% 73000000130023,prismNat% 73000000130024,prismNat% 73000000130025]
def pay2_1_0_26 : Int := Stream.word (prismNat% 73003012000026)
theorem stamp2_1_0_26 : Run route2 (trace route2 (zeros core)) core list2_1_0_26 pay2_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_0_26
end
end Thomson.Prism.Route.Spin42.After73B
