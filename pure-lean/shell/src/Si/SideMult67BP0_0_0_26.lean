import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_0_26 : List Nat := [prismNat% 67000000120000,prismNat% 67000000120001,prismNat% 67000000120002,prismNat% 67000000120003,prismNat% 67000000120004,prismNat% 67000000120005,prismNat% 67000000120006,prismNat% 67000000120007,prismNat% 67000000120008,prismNat% 67000000120009,prismNat% 67000000120010,prismNat% 67000000120011,prismNat% 67000000120012,prismNat% 67000000120013,prismNat% 67000000120014,prismNat% 67000000120015,prismNat% 67000000120016,prismNat% 67000000120017,prismNat% 67000000120018,prismNat% 67000000120019,prismNat% 67000000120020,prismNat% 67000000120021,prismNat% 67000000120022,prismNat% 67000000120023,prismNat% 67000000120024,prismNat% 67000000120025]
def pay0_0_0_26 : Int := Stream.word (prismNat% 67003000000026)
theorem stamp0_0_0_26 : Run route0 (trace route0 (zeros core)) core list0_0_0_26 pay0_0_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_0_26
end
end Thomson.Prism.Route.Spin42.After67B
