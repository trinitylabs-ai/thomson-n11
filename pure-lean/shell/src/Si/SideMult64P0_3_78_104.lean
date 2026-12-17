import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_78_104 : List Nat := [prismNat% 64000000110078,prismNat% 64000000110079,prismNat% 64000000110080,prismNat% 64000000110081,prismNat% 64000000110082,prismNat% 64000000110083,prismNat% 64000000110084,prismNat% 64000000110085,prismNat% 64000000110086,prismNat% 64000000110087,prismNat% 64000000110088,prismNat% 64000000110089,prismNat% 64000000110090,prismNat% 64000000110091,prismNat% 64000000110092,prismNat% 64000000110093,prismNat% 64000000110094,prismNat% 64000000110095,prismNat% 64000000110096,prismNat% 64000000110097,prismNat% 64000000110098,prismNat% 64000000110099,prismNat% 64000000110100,prismNat% 64000000110101,prismNat% 64000000110102,prismNat% 64000000110103]
def pay0_3_78_104 : Int := Stream.word (prismNat% 64002030078104)
theorem stamp0_3_78_104 : Run route0 (trace route0 (zeros core)) core list0_3_78_104 pay0_3_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_78_104
end
end Thomson.Prism.Route.Spin42.After64
