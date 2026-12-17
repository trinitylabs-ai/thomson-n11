import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_0_26 : List Nat := [prismNat% 73000000090000,prismNat% 73000000090001,prismNat% 73000000090002,prismNat% 73000000090003,prismNat% 73000000090004,prismNat% 73000000090005,prismNat% 73000000090006,prismNat% 73000000090007,prismNat% 73000000090008,prismNat% 73000000090009,prismNat% 73000000090010,prismNat% 73000000090011,prismNat% 73000000090012,prismNat% 73000000090013,prismNat% 73000000090014,prismNat% 73000000090015,prismNat% 73000000090016,prismNat% 73000000090017,prismNat% 73000000090018,prismNat% 73000000090019,prismNat% 73000000090020,prismNat% 73000000090021,prismNat% 73000000090022,prismNat% 73000000090023,prismNat% 73000000090024,prismNat% 73000000090025]
def pay0_1_0_26 : Int := Stream.word (prismNat% 73002010000026)
theorem stamp0_1_0_26 : Run route0 (trace route0 (zeros core)) core list0_1_0_26 pay0_1_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_0_26
end
end Thomson.Prism.Route.Spin42.After73
