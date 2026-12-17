import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_78_104 : List Nat := [prismNat% 42000000090078,prismNat% 42000000090079,prismNat% 42000000090080,prismNat% 42000000090081,prismNat% 42000000090082,prismNat% 42000000090083,prismNat% 42000000090084,prismNat% 42000000090085,prismNat% 42000000090086,prismNat% 42000000090087,prismNat% 42000000090088,prismNat% 42000000090089,prismNat% 42000000090090,prismNat% 42000000090091,prismNat% 42000000090092,prismNat% 42000000090093,prismNat% 42000000090094,prismNat% 42000000090095,prismNat% 42000000090096,prismNat% 42000000090097,prismNat% 42000000090098,prismNat% 42000000090099,prismNat% 42000000090100,prismNat% 42000000090101,prismNat% 42000000090102,prismNat% 42000000090103]
def pay2_1_78_104 : Int := Stream.word (prismNat% 42002012078104)
theorem stamp2_1_78_104 : Run route2 (trace route2 (zeros core)) core list2_1_78_104 pay2_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_78_104
end
end Thomson.Prism.Route.Spin42
