import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_52_78 : List Nat := [prismNat% 64000000080052,prismNat% 64000000080053,prismNat% 64000000080054,prismNat% 64000000080055,prismNat% 64000000080056,prismNat% 64000000080057,prismNat% 64000000080058,prismNat% 64000000080059,prismNat% 64000000080060,prismNat% 64000000080061,prismNat% 64000000080062,prismNat% 64000000080063,prismNat% 64000000080064,prismNat% 64000000080065,prismNat% 64000000080066,prismNat% 64000000080067,prismNat% 64000000080068,prismNat% 64000000080069,prismNat% 64000000080070,prismNat% 64000000080071,prismNat% 64000000080072,prismNat% 64000000080073,prismNat% 64000000080074,prismNat% 64000000080075,prismNat% 64000000080076,prismNat% 64000000080077]
def pay1_0_52_78 : Int := Stream.word (prismNat% 64002001052078)
theorem stamp1_0_52_78 : Run route1 (trace route1 (zeros core)) core list1_0_52_78 pay1_0_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_52_78
end
end Thomson.Prism.Route.Spin42.After64
