import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_78_104 : List Nat := [prismNat% 48000000110078,prismNat% 48000000110079,prismNat% 48000000110080,prismNat% 48000000110081,prismNat% 48000000110082,prismNat% 48000000110083,prismNat% 48000000110084,prismNat% 48000000110085,prismNat% 48000000110086,prismNat% 48000000110087,prismNat% 48000000110088,prismNat% 48000000110089,prismNat% 48000000110090,prismNat% 48000000110091,prismNat% 48000000110092,prismNat% 48000000110093,prismNat% 48000000110094,prismNat% 48000000110095,prismNat% 48000000110096,prismNat% 48000000110097,prismNat% 48000000110098,prismNat% 48000000110099,prismNat% 48000000110100,prismNat% 48000000110101,prismNat% 48000000110102,prismNat% 48000000110103]
def pay0_3_78_104 : Int := Stream.word (prismNat% 48002030078104)
theorem stamp0_3_78_104 : Run route0 (trace route0 (zeros core)) core list0_3_78_104 pay0_3_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_78_104
end
end Thomson.Prism.Route.Spin42.Late
