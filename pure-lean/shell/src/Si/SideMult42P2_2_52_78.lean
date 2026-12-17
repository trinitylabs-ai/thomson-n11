import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_52_78 : List Nat := [prismNat% 42000000100052,prismNat% 42000000100053,prismNat% 42000000100054,prismNat% 42000000100055,prismNat% 42000000100056,prismNat% 42000000100057,prismNat% 42000000100058,prismNat% 42000000100059,prismNat% 42000000100060,prismNat% 42000000100061,prismNat% 42000000100062,prismNat% 42000000100063,prismNat% 42000000100064,prismNat% 42000000100065,prismNat% 42000000100066,prismNat% 42000000100067,prismNat% 42000000100068,prismNat% 42000000100069,prismNat% 42000000100070,prismNat% 42000000100071,prismNat% 42000000100072,prismNat% 42000000100073,prismNat% 42000000100074,prismNat% 42000000100075,prismNat% 42000000100076,prismNat% 42000000100077]
def pay2_2_52_78 : Int := Stream.word (prismNat% 42002022052078)
theorem stamp2_2_52_78 : Run route2 (trace route2 (zeros core)) core list2_2_52_78 pay2_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_52_78
end
end Thomson.Prism.Route.Spin42
