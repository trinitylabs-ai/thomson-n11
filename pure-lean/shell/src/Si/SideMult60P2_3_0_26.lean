import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_0_26 : List Nat := [prismNat% 60000000110000,prismNat% 60000000110001,prismNat% 60000000110002,prismNat% 60000000110003,prismNat% 60000000110004,prismNat% 60000000110005,prismNat% 60000000110006,prismNat% 60000000110007,prismNat% 60000000110008,prismNat% 60000000110009,prismNat% 60000000110010,prismNat% 60000000110011,prismNat% 60000000110012,prismNat% 60000000110013,prismNat% 60000000110014,prismNat% 60000000110015,prismNat% 60000000110016,prismNat% 60000000110017,prismNat% 60000000110018,prismNat% 60000000110019,prismNat% 60000000110020,prismNat% 60000000110021,prismNat% 60000000110022,prismNat% 60000000110023,prismNat% 60000000110024,prismNat% 60000000110025]
def pay2_3_0_26 : Int := Stream.word (prismNat% 60002032000026)
theorem stamp2_3_0_26 : Run route2 (trace route2 (zeros core)) core list2_3_0_26 pay2_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_0_26
end
end Thomson.Prism.Route.Spin42.After60
