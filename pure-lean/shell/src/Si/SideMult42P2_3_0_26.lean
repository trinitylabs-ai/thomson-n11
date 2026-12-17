import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_0_26 : List Nat := [prismNat% 42000000110000,prismNat% 42000000110001,prismNat% 42000000110002,prismNat% 42000000110003,prismNat% 42000000110004,prismNat% 42000000110005,prismNat% 42000000110006,prismNat% 42000000110007,prismNat% 42000000110008,prismNat% 42000000110009,prismNat% 42000000110010,prismNat% 42000000110011,prismNat% 42000000110012,prismNat% 42000000110013,prismNat% 42000000110014,prismNat% 42000000110015,prismNat% 42000000110016,prismNat% 42000000110017,prismNat% 42000000110018,prismNat% 42000000110019,prismNat% 42000000110020,prismNat% 42000000110021,prismNat% 42000000110022,prismNat% 42000000110023,prismNat% 42000000110024,prismNat% 42000000110025]
def pay2_3_0_26 : Int := Stream.word (prismNat% 42002032000026)
theorem stamp2_3_0_26 : Run route2 (trace route2 (zeros core)) core list2_3_0_26 pay2_3_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_0_26
end
end Thomson.Prism.Route.Spin42
