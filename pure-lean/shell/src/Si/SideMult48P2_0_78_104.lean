import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_78_104 : List Nat := [prismNat% 48000000080078,prismNat% 48000000080079,prismNat% 48000000080080,prismNat% 48000000080081,prismNat% 48000000080082,prismNat% 48000000080083,prismNat% 48000000080084,prismNat% 48000000080085,prismNat% 48000000080086,prismNat% 48000000080087,prismNat% 48000000080088,prismNat% 48000000080089,prismNat% 48000000080090,prismNat% 48000000080091,prismNat% 48000000080092,prismNat% 48000000080093,prismNat% 48000000080094,prismNat% 48000000080095,prismNat% 48000000080096,prismNat% 48000000080097,prismNat% 48000000080098,prismNat% 48000000080099,prismNat% 48000000080100,prismNat% 48000000080101,prismNat% 48000000080102,prismNat% 48000000080103]
def pay2_0_78_104 : Int := Stream.word (prismNat% 48002002078104)
theorem stamp2_0_78_104 : Run route2 (trace route2 (zeros core)) core list2_0_78_104 pay2_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_78_104
end
end Thomson.Prism.Route.Spin42.Late
