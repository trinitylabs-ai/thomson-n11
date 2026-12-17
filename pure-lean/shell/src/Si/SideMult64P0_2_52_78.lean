import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_52_78 : List Nat := [prismNat% 64000000100052,prismNat% 64000000100053,prismNat% 64000000100054,prismNat% 64000000100055,prismNat% 64000000100056,prismNat% 64000000100057,prismNat% 64000000100058,prismNat% 64000000100059,prismNat% 64000000100060,prismNat% 64000000100061,prismNat% 64000000100062,prismNat% 64000000100063,prismNat% 64000000100064,prismNat% 64000000100065,prismNat% 64000000100066,prismNat% 64000000100067,prismNat% 64000000100068,prismNat% 64000000100069,prismNat% 64000000100070,prismNat% 64000000100071,prismNat% 64000000100072,prismNat% 64000000100073,prismNat% 64000000100074,prismNat% 64000000100075,prismNat% 64000000100076,prismNat% 64000000100077]
def pay0_2_52_78 : Int := Stream.word (prismNat% 64002020052078)
theorem stamp0_2_52_78 : Run route0 (trace route0 (zeros core)) core list0_2_52_78 pay0_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_52_78
end
end Thomson.Prism.Route.Spin42.After64
