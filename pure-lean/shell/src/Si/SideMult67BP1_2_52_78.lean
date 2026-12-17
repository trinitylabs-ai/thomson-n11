import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_52_78 : List Nat := [prismNat% 67000000140052,prismNat% 67000000140053,prismNat% 67000000140054,prismNat% 67000000140055,prismNat% 67000000140056,prismNat% 67000000140057,prismNat% 67000000140058,prismNat% 67000000140059,prismNat% 67000000140060,prismNat% 67000000140061,prismNat% 67000000140062,prismNat% 67000000140063,prismNat% 67000000140064,prismNat% 67000000140065,prismNat% 67000000140066,prismNat% 67000000140067,prismNat% 67000000140068,prismNat% 67000000140069,prismNat% 67000000140070,prismNat% 67000000140071,prismNat% 67000000140072,prismNat% 67000000140073,prismNat% 67000000140074,prismNat% 67000000140075,prismNat% 67000000140076,prismNat% 67000000140077]
def pay1_2_52_78 : Int := Stream.word (prismNat% 67003021052078)
theorem stamp1_2_52_78 : Run route1 (trace route1 (zeros core)) core list1_2_52_78 pay1_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_52_78
end
end Thomson.Prism.Route.Spin42.After67B
