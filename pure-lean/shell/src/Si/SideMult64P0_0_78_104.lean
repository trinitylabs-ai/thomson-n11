import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_78_104 : List Nat := [prismNat% 64000000080078,prismNat% 64000000080079,prismNat% 64000000080080,prismNat% 64000000080081,prismNat% 64000000080082,prismNat% 64000000080083,prismNat% 64000000080084,prismNat% 64000000080085,prismNat% 64000000080086,prismNat% 64000000080087,prismNat% 64000000080088,prismNat% 64000000080089,prismNat% 64000000080090,prismNat% 64000000080091,prismNat% 64000000080092,prismNat% 64000000080093,prismNat% 64000000080094,prismNat% 64000000080095,prismNat% 64000000080096,prismNat% 64000000080097,prismNat% 64000000080098,prismNat% 64000000080099,prismNat% 64000000080100,prismNat% 64000000080101,prismNat% 64000000080102,prismNat% 64000000080103]
def pay0_0_78_104 : Int := Stream.word (prismNat% 64002000078104)
theorem stamp0_0_78_104 : Run route0 (trace route0 (zeros core)) core list0_0_78_104 pay0_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_78_104
end
end Thomson.Prism.Route.Spin42.After64
