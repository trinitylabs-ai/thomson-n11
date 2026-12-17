import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_78_104 : List Nat := [prismNat% 73000000150078,prismNat% 73000000150079,prismNat% 73000000150080,prismNat% 73000000150081,prismNat% 73000000150082,prismNat% 73000000150083,prismNat% 73000000150084,prismNat% 73000000150085,prismNat% 73000000150086,prismNat% 73000000150087,prismNat% 73000000150088,prismNat% 73000000150089,prismNat% 73000000150090,prismNat% 73000000150091,prismNat% 73000000150092,prismNat% 73000000150093,prismNat% 73000000150094,prismNat% 73000000150095,prismNat% 73000000150096,prismNat% 73000000150097,prismNat% 73000000150098,prismNat% 73000000150099,prismNat% 73000000150100,prismNat% 73000000150101,prismNat% 73000000150102,prismNat% 73000000150103]
def pay0_3_78_104 : Int := Stream.word (prismNat% 73003030078104)
theorem stamp0_3_78_104 : Run route0 (trace route0 (zeros core)) core list0_3_78_104 pay0_3_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_78_104
end
end Thomson.Prism.Route.Spin42.After73B
