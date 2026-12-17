import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_0_26 : List Nat := [prismNat% 42000000090000,prismNat% 42000000090001,prismNat% 42000000090002,prismNat% 42000000090003,prismNat% 42000000090004,prismNat% 42000000090005,prismNat% 42000000090006,prismNat% 42000000090007,prismNat% 42000000090008,prismNat% 42000000090009,prismNat% 42000000090010,prismNat% 42000000090011,prismNat% 42000000090012,prismNat% 42000000090013,prismNat% 42000000090014,prismNat% 42000000090015,prismNat% 42000000090016,prismNat% 42000000090017,prismNat% 42000000090018,prismNat% 42000000090019,prismNat% 42000000090020,prismNat% 42000000090021,prismNat% 42000000090022,prismNat% 42000000090023,prismNat% 42000000090024,prismNat% 42000000090025]
def pay2_1_0_26 : Int := Stream.word (prismNat% 42002012000026)
theorem stamp2_1_0_26 : Run route2 (trace route2 (zeros core)) core list2_1_0_26 pay2_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_0_26
end
end Thomson.Prism.Route.Spin42
