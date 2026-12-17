import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_52_78 : List Nat := [prismNat% 73000000130052,prismNat% 73000000130053,prismNat% 73000000130054,prismNat% 73000000130055,prismNat% 73000000130056,prismNat% 73000000130057,prismNat% 73000000130058,prismNat% 73000000130059,prismNat% 73000000130060,prismNat% 73000000130061,prismNat% 73000000130062,prismNat% 73000000130063,prismNat% 73000000130064,prismNat% 73000000130065,prismNat% 73000000130066,prismNat% 73000000130067,prismNat% 73000000130068,prismNat% 73000000130069,prismNat% 73000000130070,prismNat% 73000000130071,prismNat% 73000000130072,prismNat% 73000000130073,prismNat% 73000000130074,prismNat% 73000000130075,prismNat% 73000000130076,prismNat% 73000000130077]
def pay1_1_52_78 : Int := Stream.word (prismNat% 73003011052078)
theorem stamp1_1_52_78 : Run route1 (trace route1 (zeros core)) core list1_1_52_78 pay1_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_52_78
end
end Thomson.Prism.Route.Spin42.After73B
