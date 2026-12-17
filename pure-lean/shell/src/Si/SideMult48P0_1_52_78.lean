import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_52_78 : List Nat := [prismNat% 48000000090052,prismNat% 48000000090053,prismNat% 48000000090054,prismNat% 48000000090055,prismNat% 48000000090056,prismNat% 48000000090057,prismNat% 48000000090058,prismNat% 48000000090059,prismNat% 48000000090060,prismNat% 48000000090061,prismNat% 48000000090062,prismNat% 48000000090063,prismNat% 48000000090064,prismNat% 48000000090065,prismNat% 48000000090066,prismNat% 48000000090067,prismNat% 48000000090068,prismNat% 48000000090069,prismNat% 48000000090070,prismNat% 48000000090071,prismNat% 48000000090072,prismNat% 48000000090073,prismNat% 48000000090074,prismNat% 48000000090075,prismNat% 48000000090076,prismNat% 48000000090077]
def pay0_1_52_78 : Int := Stream.word (prismNat% 48002010052078)
theorem stamp0_1_52_78 : Run route0 (trace route0 (zeros core)) core list0_1_52_78 pay0_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_52_78
end
end Thomson.Prism.Route.Spin42.Late
