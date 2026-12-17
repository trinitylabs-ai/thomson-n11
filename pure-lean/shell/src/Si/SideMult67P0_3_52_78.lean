import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_52_78 : List Nat := [prismNat% 67000000110052,prismNat% 67000000110053,prismNat% 67000000110054,prismNat% 67000000110055,prismNat% 67000000110056,prismNat% 67000000110057,prismNat% 67000000110058,prismNat% 67000000110059,prismNat% 67000000110060,prismNat% 67000000110061,prismNat% 67000000110062,prismNat% 67000000110063,prismNat% 67000000110064,prismNat% 67000000110065,prismNat% 67000000110066,prismNat% 67000000110067,prismNat% 67000000110068,prismNat% 67000000110069,prismNat% 67000000110070,prismNat% 67000000110071,prismNat% 67000000110072,prismNat% 67000000110073,prismNat% 67000000110074,prismNat% 67000000110075,prismNat% 67000000110076,prismNat% 67000000110077]
def pay0_3_52_78 : Int := Stream.word (prismNat% 67002030052078)
theorem stamp0_3_52_78 : Run route0 (trace route0 (zeros core)) core list0_3_52_78 pay0_3_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_52_78
end
end Thomson.Prism.Route.Spin42.After67
