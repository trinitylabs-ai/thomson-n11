import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_78_104 : List Nat := [prismNat% 73000000090078,prismNat% 73000000090079,prismNat% 73000000090080,prismNat% 73000000090081,prismNat% 73000000090082,prismNat% 73000000090083,prismNat% 73000000090084,prismNat% 73000000090085,prismNat% 73000000090086,prismNat% 73000000090087,prismNat% 73000000090088,prismNat% 73000000090089,prismNat% 73000000090090,prismNat% 73000000090091,prismNat% 73000000090092,prismNat% 73000000090093,prismNat% 73000000090094,prismNat% 73000000090095,prismNat% 73000000090096,prismNat% 73000000090097,prismNat% 73000000090098,prismNat% 73000000090099,prismNat% 73000000090100,prismNat% 73000000090101,prismNat% 73000000090102,prismNat% 73000000090103]
def pay0_1_78_104 : Int := Stream.word (prismNat% 73002010078104)
theorem stamp0_1_78_104 : Run route0 (trace route0 (zeros core)) core list0_1_78_104 pay0_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_78_104
end
end Thomson.Prism.Route.Spin42.After73
