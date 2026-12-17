import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_52_78 : List Nat := [prismNat% 60000000080052,prismNat% 60000000080053,prismNat% 60000000080054,prismNat% 60000000080055,prismNat% 60000000080056,prismNat% 60000000080057,prismNat% 60000000080058,prismNat% 60000000080059,prismNat% 60000000080060,prismNat% 60000000080061,prismNat% 60000000080062,prismNat% 60000000080063,prismNat% 60000000080064,prismNat% 60000000080065,prismNat% 60000000080066,prismNat% 60000000080067,prismNat% 60000000080068,prismNat% 60000000080069,prismNat% 60000000080070,prismNat% 60000000080071,prismNat% 60000000080072,prismNat% 60000000080073,prismNat% 60000000080074,prismNat% 60000000080075,prismNat% 60000000080076,prismNat% 60000000080077]
def pay2_0_52_78 : Int := Stream.word (prismNat% 60002002052078)
theorem stamp2_0_52_78 : Run route2 (trace route2 (zeros core)) core list2_0_52_78 pay2_0_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_52_78
end
end Thomson.Prism.Route.Spin42.After60
