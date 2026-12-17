import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_52_78 : List Nat := [prismNat% 42000000110052,prismNat% 42000000110053,prismNat% 42000000110054,prismNat% 42000000110055,prismNat% 42000000110056,prismNat% 42000000110057,prismNat% 42000000110058,prismNat% 42000000110059,prismNat% 42000000110060,prismNat% 42000000110061,prismNat% 42000000110062,prismNat% 42000000110063,prismNat% 42000000110064,prismNat% 42000000110065,prismNat% 42000000110066,prismNat% 42000000110067,prismNat% 42000000110068,prismNat% 42000000110069,prismNat% 42000000110070,prismNat% 42000000110071,prismNat% 42000000110072,prismNat% 42000000110073,prismNat% 42000000110074,prismNat% 42000000110075,prismNat% 42000000110076,prismNat% 42000000110077]
def pay0_3_52_78 : Int := Stream.word (prismNat% 42002030052078)
theorem stamp0_3_52_78 : Run route0 (trace route0 (zeros core)) core list0_3_52_78 pay0_3_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_52_78
end
end Thomson.Prism.Route.Spin42
