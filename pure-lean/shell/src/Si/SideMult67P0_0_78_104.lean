import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_78_104 : List Nat := [prismNat% 67000000080078,prismNat% 67000000080079,prismNat% 67000000080080,prismNat% 67000000080081,prismNat% 67000000080082,prismNat% 67000000080083,prismNat% 67000000080084,prismNat% 67000000080085,prismNat% 67000000080086,prismNat% 67000000080087,prismNat% 67000000080088,prismNat% 67000000080089,prismNat% 67000000080090,prismNat% 67000000080091,prismNat% 67000000080092,prismNat% 67000000080093,prismNat% 67000000080094,prismNat% 67000000080095,prismNat% 67000000080096,prismNat% 67000000080097,prismNat% 67000000080098,prismNat% 67000000080099,prismNat% 67000000080100,prismNat% 67000000080101,prismNat% 67000000080102,prismNat% 67000000080103]
def pay0_0_78_104 : Int := Stream.word (prismNat% 67002000078104)
theorem stamp0_0_78_104 : Run route0 (trace route0 (zeros core)) core list0_0_78_104 pay0_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_78_104
end
end Thomson.Prism.Route.Spin42.After67
