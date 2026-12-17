import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_52_78 : List Nat := [prismNat% 67000000130052,prismNat% 67000000130053,prismNat% 67000000130054,prismNat% 67000000130055,prismNat% 67000000130056,prismNat% 67000000130057,prismNat% 67000000130058,prismNat% 67000000130059,prismNat% 67000000130060,prismNat% 67000000130061,prismNat% 67000000130062,prismNat% 67000000130063,prismNat% 67000000130064,prismNat% 67000000130065,prismNat% 67000000130066,prismNat% 67000000130067,prismNat% 67000000130068,prismNat% 67000000130069,prismNat% 67000000130070,prismNat% 67000000130071,prismNat% 67000000130072,prismNat% 67000000130073,prismNat% 67000000130074,prismNat% 67000000130075,prismNat% 67000000130076,prismNat% 67000000130077]
def pay1_1_52_78 : Int := Stream.word (prismNat% 67003011052078)
theorem stamp1_1_52_78 : Run route1 (trace route1 (zeros core)) core list1_1_52_78 pay1_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_52_78
end
end Thomson.Prism.Route.Spin42.After67B
