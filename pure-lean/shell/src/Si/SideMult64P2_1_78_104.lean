import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_78_104 : List Nat := [prismNat% 64000000090078,prismNat% 64000000090079,prismNat% 64000000090080,prismNat% 64000000090081,prismNat% 64000000090082,prismNat% 64000000090083,prismNat% 64000000090084,prismNat% 64000000090085,prismNat% 64000000090086,prismNat% 64000000090087,prismNat% 64000000090088,prismNat% 64000000090089,prismNat% 64000000090090,prismNat% 64000000090091,prismNat% 64000000090092,prismNat% 64000000090093,prismNat% 64000000090094,prismNat% 64000000090095,prismNat% 64000000090096,prismNat% 64000000090097,prismNat% 64000000090098,prismNat% 64000000090099,prismNat% 64000000090100,prismNat% 64000000090101,prismNat% 64000000090102,prismNat% 64000000090103]
def pay2_1_78_104 : Int := Stream.word (prismNat% 64002012078104)
theorem stamp2_1_78_104 : Run route2 (trace route2 (zeros core)) core list2_1_78_104 pay2_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_78_104
end
end Thomson.Prism.Route.Spin42.After64
