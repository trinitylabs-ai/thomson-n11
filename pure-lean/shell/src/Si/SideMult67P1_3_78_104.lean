import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_78_104 : List Nat := [prismNat% 67000000110078,prismNat% 67000000110079,prismNat% 67000000110080,prismNat% 67000000110081,prismNat% 67000000110082,prismNat% 67000000110083,prismNat% 67000000110084,prismNat% 67000000110085,prismNat% 67000000110086,prismNat% 67000000110087,prismNat% 67000000110088,prismNat% 67000000110089,prismNat% 67000000110090,prismNat% 67000000110091,prismNat% 67000000110092,prismNat% 67000000110093,prismNat% 67000000110094,prismNat% 67000000110095,prismNat% 67000000110096,prismNat% 67000000110097,prismNat% 67000000110098,prismNat% 67000000110099,prismNat% 67000000110100,prismNat% 67000000110101,prismNat% 67000000110102,prismNat% 67000000110103]
def pay1_3_78_104 : Int := Stream.word (prismNat% 67002031078104)
theorem stamp1_3_78_104 : Run route1 (trace route1 (zeros core)) core list1_3_78_104 pay1_3_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_78_104
end
end Thomson.Prism.Route.Spin42.After67
