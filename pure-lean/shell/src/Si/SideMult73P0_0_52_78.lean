import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_52_78 : List Nat := [prismNat% 73000000080052,prismNat% 73000000080053,prismNat% 73000000080054,prismNat% 73000000080055,prismNat% 73000000080056,prismNat% 73000000080057,prismNat% 73000000080058,prismNat% 73000000080059,prismNat% 73000000080060,prismNat% 73000000080061,prismNat% 73000000080062,prismNat% 73000000080063,prismNat% 73000000080064,prismNat% 73000000080065,prismNat% 73000000080066,prismNat% 73000000080067,prismNat% 73000000080068,prismNat% 73000000080069,prismNat% 73000000080070,prismNat% 73000000080071,prismNat% 73000000080072,prismNat% 73000000080073,prismNat% 73000000080074,prismNat% 73000000080075,prismNat% 73000000080076,prismNat% 73000000080077]
def pay0_0_52_78 : Int := Stream.word (prismNat% 73002000052078)
theorem stamp0_0_52_78 : Run route0 (trace route0 (zeros core)) core list0_0_52_78 pay0_0_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_52_78
end
end Thomson.Prism.Route.Spin42.After73
