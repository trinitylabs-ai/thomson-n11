import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_52_78 : List Nat := [prismNat% 67000000100052,prismNat% 67000000100053,prismNat% 67000000100054,prismNat% 67000000100055,prismNat% 67000000100056,prismNat% 67000000100057,prismNat% 67000000100058,prismNat% 67000000100059,prismNat% 67000000100060,prismNat% 67000000100061,prismNat% 67000000100062,prismNat% 67000000100063,prismNat% 67000000100064,prismNat% 67000000100065,prismNat% 67000000100066,prismNat% 67000000100067,prismNat% 67000000100068,prismNat% 67000000100069,prismNat% 67000000100070,prismNat% 67000000100071,prismNat% 67000000100072,prismNat% 67000000100073,prismNat% 67000000100074,prismNat% 67000000100075,prismNat% 67000000100076,prismNat% 67000000100077]
def pay1_2_52_78 : Int := Stream.word (prismNat% 67002021052078)
theorem stamp1_2_52_78 : Run route1 (trace route1 (zeros core)) core list1_2_52_78 pay1_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_52_78
end
end Thomson.Prism.Route.Spin42.After67
