import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_78_104 : List Nat := [prismNat% 73000000080078,prismNat% 73000000080079,prismNat% 73000000080080,prismNat% 73000000080081,prismNat% 73000000080082,prismNat% 73000000080083,prismNat% 73000000080084,prismNat% 73000000080085,prismNat% 73000000080086,prismNat% 73000000080087,prismNat% 73000000080088,prismNat% 73000000080089,prismNat% 73000000080090,prismNat% 73000000080091,prismNat% 73000000080092,prismNat% 73000000080093,prismNat% 73000000080094,prismNat% 73000000080095,prismNat% 73000000080096,prismNat% 73000000080097,prismNat% 73000000080098,prismNat% 73000000080099,prismNat% 73000000080100,prismNat% 73000000080101,prismNat% 73000000080102,prismNat% 73000000080103]
def pay2_0_78_104 : Int := Stream.word (prismNat% 73002002078104)
theorem stamp2_0_78_104 : Run route2 (trace route2 (zeros core)) core list2_0_78_104 pay2_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_78_104
end
end Thomson.Prism.Route.Spin42.After73
