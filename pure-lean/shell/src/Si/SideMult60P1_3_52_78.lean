import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_52_78 : List Nat := [prismNat% 60000000110052,prismNat% 60000000110053,prismNat% 60000000110054,prismNat% 60000000110055,prismNat% 60000000110056,prismNat% 60000000110057,prismNat% 60000000110058,prismNat% 60000000110059,prismNat% 60000000110060,prismNat% 60000000110061,prismNat% 60000000110062,prismNat% 60000000110063,prismNat% 60000000110064,prismNat% 60000000110065,prismNat% 60000000110066,prismNat% 60000000110067,prismNat% 60000000110068,prismNat% 60000000110069,prismNat% 60000000110070,prismNat% 60000000110071,prismNat% 60000000110072,prismNat% 60000000110073,prismNat% 60000000110074,prismNat% 60000000110075,prismNat% 60000000110076,prismNat% 60000000110077]
def pay1_3_52_78 : Int := Stream.word (prismNat% 60002031052078)
theorem stamp1_3_52_78 : Run route1 (trace route1 (zeros core)) core list1_3_52_78 pay1_3_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_52_78
end
end Thomson.Prism.Route.Spin42.After60
