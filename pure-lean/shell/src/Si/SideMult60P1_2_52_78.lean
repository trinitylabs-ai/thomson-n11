import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_52_78 : List Nat := [prismNat% 60000000100052,prismNat% 60000000100053,prismNat% 60000000100054,prismNat% 60000000100055,prismNat% 60000000100056,prismNat% 60000000100057,prismNat% 60000000100058,prismNat% 60000000100059,prismNat% 60000000100060,prismNat% 60000000100061,prismNat% 60000000100062,prismNat% 60000000100063,prismNat% 60000000100064,prismNat% 60000000100065,prismNat% 60000000100066,prismNat% 60000000100067,prismNat% 60000000100068,prismNat% 60000000100069,prismNat% 60000000100070,prismNat% 60000000100071,prismNat% 60000000100072,prismNat% 60000000100073,prismNat% 60000000100074,prismNat% 60000000100075,prismNat% 60000000100076,prismNat% 60000000100077]
def pay1_2_52_78 : Int := Stream.word (prismNat% 60002021052078)
theorem stamp1_2_52_78 : Run route1 (trace route1 (zeros core)) core list1_2_52_78 pay1_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_52_78
end
end Thomson.Prism.Route.Spin42.After60
