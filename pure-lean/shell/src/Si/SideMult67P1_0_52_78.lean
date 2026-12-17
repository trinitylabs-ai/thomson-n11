import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_52_78 : List Nat := [prismNat% 67000000080052,prismNat% 67000000080053,prismNat% 67000000080054,prismNat% 67000000080055,prismNat% 67000000080056,prismNat% 67000000080057,prismNat% 67000000080058,prismNat% 67000000080059,prismNat% 67000000080060,prismNat% 67000000080061,prismNat% 67000000080062,prismNat% 67000000080063,prismNat% 67000000080064,prismNat% 67000000080065,prismNat% 67000000080066,prismNat% 67000000080067,prismNat% 67000000080068,prismNat% 67000000080069,prismNat% 67000000080070,prismNat% 67000000080071,prismNat% 67000000080072,prismNat% 67000000080073,prismNat% 67000000080074,prismNat% 67000000080075,prismNat% 67000000080076,prismNat% 67000000080077]
def pay1_0_52_78 : Int := Stream.word (prismNat% 67002001052078)
theorem stamp1_0_52_78 : Run route1 (trace route1 (zeros core)) core list1_0_52_78 pay1_0_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_52_78
end
end Thomson.Prism.Route.Spin42.After67
