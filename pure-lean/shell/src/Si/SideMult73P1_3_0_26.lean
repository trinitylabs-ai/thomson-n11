import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_0_26 : List Nat := [prismNat% 73000000110000,prismNat% 73000000110001,prismNat% 73000000110002,prismNat% 73000000110003,prismNat% 73000000110004,prismNat% 73000000110005,prismNat% 73000000110006,prismNat% 73000000110007,prismNat% 73000000110008,prismNat% 73000000110009,prismNat% 73000000110010,prismNat% 73000000110011,prismNat% 73000000110012,prismNat% 73000000110013,prismNat% 73000000110014,prismNat% 73000000110015,prismNat% 73000000110016,prismNat% 73000000110017,prismNat% 73000000110018,prismNat% 73000000110019,prismNat% 73000000110020,prismNat% 73000000110021,prismNat% 73000000110022,prismNat% 73000000110023,prismNat% 73000000110024,prismNat% 73000000110025]
def pay1_3_0_26 : Int := Stream.word (prismNat% 73002031000026)
theorem stamp1_3_0_26 : Run route1 (trace route1 (zeros core)) core list1_3_0_26 pay1_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_0_26
end
end Thomson.Prism.Route.Spin42.After73
