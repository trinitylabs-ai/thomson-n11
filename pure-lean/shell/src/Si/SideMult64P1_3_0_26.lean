import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_0_26 : List Nat := [prismNat% 64000000110000,prismNat% 64000000110001,prismNat% 64000000110002,prismNat% 64000000110003,prismNat% 64000000110004,prismNat% 64000000110005,prismNat% 64000000110006,prismNat% 64000000110007,prismNat% 64000000110008,prismNat% 64000000110009,prismNat% 64000000110010,prismNat% 64000000110011,prismNat% 64000000110012,prismNat% 64000000110013,prismNat% 64000000110014,prismNat% 64000000110015,prismNat% 64000000110016,prismNat% 64000000110017,prismNat% 64000000110018,prismNat% 64000000110019,prismNat% 64000000110020,prismNat% 64000000110021,prismNat% 64000000110022,prismNat% 64000000110023,prismNat% 64000000110024,prismNat% 64000000110025]
def pay1_3_0_26 : Int := Stream.word (prismNat% 64002031000026)
theorem stamp1_3_0_26 : Run route1 (trace route1 (zeros core)) core list1_3_0_26 pay1_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_0_26
end
end Thomson.Prism.Route.Spin42.After64
