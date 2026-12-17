import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_52_78 : List Nat := [prismNat% 48000000080052,prismNat% 48000000080053,prismNat% 48000000080054,prismNat% 48000000080055,prismNat% 48000000080056,prismNat% 48000000080057,prismNat% 48000000080058,prismNat% 48000000080059,prismNat% 48000000080060,prismNat% 48000000080061,prismNat% 48000000080062,prismNat% 48000000080063,prismNat% 48000000080064,prismNat% 48000000080065,prismNat% 48000000080066,prismNat% 48000000080067,prismNat% 48000000080068,prismNat% 48000000080069,prismNat% 48000000080070,prismNat% 48000000080071,prismNat% 48000000080072,prismNat% 48000000080073,prismNat% 48000000080074,prismNat% 48000000080075,prismNat% 48000000080076,prismNat% 48000000080077]
def pay1_0_52_78 : Int := Stream.word (prismNat% 48002001052078)
theorem stamp1_0_52_78 : Run route1 (trace route1 (zeros core)) core list1_0_52_78 pay1_0_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_52_78
end
end Thomson.Prism.Route.Spin42.Late
