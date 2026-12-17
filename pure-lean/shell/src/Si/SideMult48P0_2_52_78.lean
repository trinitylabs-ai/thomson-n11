import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_52_78 : List Nat := [prismNat% 48000000100052,prismNat% 48000000100053,prismNat% 48000000100054,prismNat% 48000000100055,prismNat% 48000000100056,prismNat% 48000000100057,prismNat% 48000000100058,prismNat% 48000000100059,prismNat% 48000000100060,prismNat% 48000000100061,prismNat% 48000000100062,prismNat% 48000000100063,prismNat% 48000000100064,prismNat% 48000000100065,prismNat% 48000000100066,prismNat% 48000000100067,prismNat% 48000000100068,prismNat% 48000000100069,prismNat% 48000000100070,prismNat% 48000000100071,prismNat% 48000000100072,prismNat% 48000000100073,prismNat% 48000000100074,prismNat% 48000000100075,prismNat% 48000000100076,prismNat% 48000000100077]
def pay0_2_52_78 : Int := Stream.word (prismNat% 48002020052078)
theorem stamp0_2_52_78 : Run route0 (trace route0 (zeros core)) core list0_2_52_78 pay0_2_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_52_78
end
end Thomson.Prism.Route.Spin42.Late
