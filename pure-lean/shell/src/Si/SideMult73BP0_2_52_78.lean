import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_52_78 : List Nat := [prismNat% 73000000140052,prismNat% 73000000140053,prismNat% 73000000140054,prismNat% 73000000140055,prismNat% 73000000140056,prismNat% 73000000140057,prismNat% 73000000140058,prismNat% 73000000140059,prismNat% 73000000140060,prismNat% 73000000140061,prismNat% 73000000140062,prismNat% 73000000140063,prismNat% 73000000140064,prismNat% 73000000140065,prismNat% 73000000140066,prismNat% 73000000140067,prismNat% 73000000140068,prismNat% 73000000140069,prismNat% 73000000140070,prismNat% 73000000140071,prismNat% 73000000140072,prismNat% 73000000140073,prismNat% 73000000140074,prismNat% 73000000140075,prismNat% 73000000140076,prismNat% 73000000140077]
def pay0_2_52_78 : Int := Stream.word (prismNat% 73003020052078)
theorem stamp0_2_52_78 : Run route0 (trace route0 (zeros core)) core list0_2_52_78 pay0_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_52_78
end
end Thomson.Prism.Route.Spin42.After73B
