import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_78_104 : List Nat := [prismNat% 60000000090078,prismNat% 60000000090079,prismNat% 60000000090080,prismNat% 60000000090081,prismNat% 60000000090082,prismNat% 60000000090083,prismNat% 60000000090084,prismNat% 60000000090085,prismNat% 60000000090086,prismNat% 60000000090087,prismNat% 60000000090088,prismNat% 60000000090089,prismNat% 60000000090090,prismNat% 60000000090091,prismNat% 60000000090092,prismNat% 60000000090093,prismNat% 60000000090094,prismNat% 60000000090095,prismNat% 60000000090096,prismNat% 60000000090097,prismNat% 60000000090098,prismNat% 60000000090099,prismNat% 60000000090100,prismNat% 60000000090101,prismNat% 60000000090102,prismNat% 60000000090103]
def pay1_1_78_104 : Int := Stream.word (prismNat% 60002011078104)
theorem stamp1_1_78_104 : Run route1 (trace route1 (zeros core)) core list1_1_78_104 pay1_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_78_104
end
end Thomson.Prism.Route.Spin42.After60
