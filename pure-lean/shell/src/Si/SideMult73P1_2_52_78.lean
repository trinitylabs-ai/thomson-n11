import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_52_78 : List Nat := [prismNat% 73000000100052,prismNat% 73000000100053,prismNat% 73000000100054,prismNat% 73000000100055,prismNat% 73000000100056,prismNat% 73000000100057,prismNat% 73000000100058,prismNat% 73000000100059,prismNat% 73000000100060,prismNat% 73000000100061,prismNat% 73000000100062,prismNat% 73000000100063,prismNat% 73000000100064,prismNat% 73000000100065,prismNat% 73000000100066,prismNat% 73000000100067,prismNat% 73000000100068,prismNat% 73000000100069,prismNat% 73000000100070,prismNat% 73000000100071,prismNat% 73000000100072,prismNat% 73000000100073,prismNat% 73000000100074,prismNat% 73000000100075,prismNat% 73000000100076,prismNat% 73000000100077]
def pay1_2_52_78 : Int := Stream.word (prismNat% 73002021052078)
theorem stamp1_2_52_78 : Run route1 (trace route1 (zeros core)) core list1_2_52_78 pay1_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_52_78
end
end Thomson.Prism.Route.Spin42.After73
