import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_0_26 : List Nat := [prismNat% 67000000130000,prismNat% 67000000130001,prismNat% 67000000130002,prismNat% 67000000130003,prismNat% 67000000130004,prismNat% 67000000130005,prismNat% 67000000130006,prismNat% 67000000130007,prismNat% 67000000130008,prismNat% 67000000130009,prismNat% 67000000130010,prismNat% 67000000130011,prismNat% 67000000130012,prismNat% 67000000130013,prismNat% 67000000130014,prismNat% 67000000130015,prismNat% 67000000130016,prismNat% 67000000130017,prismNat% 67000000130018,prismNat% 67000000130019,prismNat% 67000000130020,prismNat% 67000000130021,prismNat% 67000000130022,prismNat% 67000000130023,prismNat% 67000000130024,prismNat% 67000000130025]
def pay2_1_0_26 : Int := Stream.word (prismNat% 67003012000026)
theorem stamp2_1_0_26 : Run route2 (trace route2 (zeros core)) core list2_1_0_26 pay2_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_0_26
end
end Thomson.Prism.Route.Spin42.After67B
