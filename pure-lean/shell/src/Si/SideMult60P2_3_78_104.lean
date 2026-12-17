import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_78_104 : List Nat := [prismNat% 60000000110078,prismNat% 60000000110079,prismNat% 60000000110080,prismNat% 60000000110081,prismNat% 60000000110082,prismNat% 60000000110083,prismNat% 60000000110084,prismNat% 60000000110085,prismNat% 60000000110086,prismNat% 60000000110087,prismNat% 60000000110088,prismNat% 60000000110089,prismNat% 60000000110090,prismNat% 60000000110091,prismNat% 60000000110092,prismNat% 60000000110093,prismNat% 60000000110094,prismNat% 60000000110095,prismNat% 60000000110096,prismNat% 60000000110097,prismNat% 60000000110098,prismNat% 60000000110099,prismNat% 60000000110100,prismNat% 60000000110101,prismNat% 60000000110102,prismNat% 60000000110103]
def pay2_3_78_104 : Int := Stream.word (prismNat% 60002032078104)
theorem stamp2_3_78_104 : Run route2 (trace route2 (zeros core)) core list2_3_78_104 pay2_3_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_78_104
end
end Thomson.Prism.Route.Spin42.After60
