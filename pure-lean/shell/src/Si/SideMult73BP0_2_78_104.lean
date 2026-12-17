import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_78_104 : List Nat := [prismNat% 73000000140078,prismNat% 73000000140079,prismNat% 73000000140080,prismNat% 73000000140081,prismNat% 73000000140082,prismNat% 73000000140083,prismNat% 73000000140084,prismNat% 73000000140085,prismNat% 73000000140086,prismNat% 73000000140087,prismNat% 73000000140088,prismNat% 73000000140089,prismNat% 73000000140090,prismNat% 73000000140091,prismNat% 73000000140092,prismNat% 73000000140093,prismNat% 73000000140094,prismNat% 73000000140095,prismNat% 73000000140096,prismNat% 73000000140097,prismNat% 73000000140098,prismNat% 73000000140099,prismNat% 73000000140100,prismNat% 73000000140101,prismNat% 73000000140102,prismNat% 73000000140103]
def pay0_2_78_104 : Int := Stream.word (prismNat% 73003020078104)
theorem stamp0_2_78_104 : Run route0 (trace route0 (zeros core)) core list0_2_78_104 pay0_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_78_104
end
end Thomson.Prism.Route.Spin42.After73B
