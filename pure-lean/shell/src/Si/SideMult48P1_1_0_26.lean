import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_0_26 : List Nat := [prismNat% 48000000090000,prismNat% 48000000090001,prismNat% 48000000090002,prismNat% 48000000090003,prismNat% 48000000090004,prismNat% 48000000090005,prismNat% 48000000090006,prismNat% 48000000090007,prismNat% 48000000090008,prismNat% 48000000090009,prismNat% 48000000090010,prismNat% 48000000090011,prismNat% 48000000090012,prismNat% 48000000090013,prismNat% 48000000090014,prismNat% 48000000090015,prismNat% 48000000090016,prismNat% 48000000090017,prismNat% 48000000090018,prismNat% 48000000090019,prismNat% 48000000090020,prismNat% 48000000090021,prismNat% 48000000090022,prismNat% 48000000090023,prismNat% 48000000090024,prismNat% 48000000090025]
def pay1_1_0_26 : Int := Stream.word (prismNat% 48002011000026)
theorem stamp1_1_0_26 : Run route1 (trace route1 (zeros core)) core list1_1_0_26 pay1_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_0_26
end
end Thomson.Prism.Route.Spin42.Late
