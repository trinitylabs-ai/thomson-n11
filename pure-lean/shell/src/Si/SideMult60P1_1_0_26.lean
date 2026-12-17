import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_0_26 : List Nat := [prismNat% 60000000090000,prismNat% 60000000090001,prismNat% 60000000090002,prismNat% 60000000090003,prismNat% 60000000090004,prismNat% 60000000090005,prismNat% 60000000090006,prismNat% 60000000090007,prismNat% 60000000090008,prismNat% 60000000090009,prismNat% 60000000090010,prismNat% 60000000090011,prismNat% 60000000090012,prismNat% 60000000090013,prismNat% 60000000090014,prismNat% 60000000090015,prismNat% 60000000090016,prismNat% 60000000090017,prismNat% 60000000090018,prismNat% 60000000090019,prismNat% 60000000090020,prismNat% 60000000090021,prismNat% 60000000090022,prismNat% 60000000090023,prismNat% 60000000090024,prismNat% 60000000090025]
def pay1_1_0_26 : Int := Stream.word (prismNat% 60002011000026)
theorem stamp1_1_0_26 : Run route1 (trace route1 (zeros core)) core list1_1_0_26 pay1_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_0_26
end
end Thomson.Prism.Route.Spin42.After60
