import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_52_78 : List Nat := [prismNat% 73000000090052,prismNat% 73000000090053,prismNat% 73000000090054,prismNat% 73000000090055,prismNat% 73000000090056,prismNat% 73000000090057,prismNat% 73000000090058,prismNat% 73000000090059,prismNat% 73000000090060,prismNat% 73000000090061,prismNat% 73000000090062,prismNat% 73000000090063,prismNat% 73000000090064,prismNat% 73000000090065,prismNat% 73000000090066,prismNat% 73000000090067,prismNat% 73000000090068,prismNat% 73000000090069,prismNat% 73000000090070,prismNat% 73000000090071,prismNat% 73000000090072,prismNat% 73000000090073,prismNat% 73000000090074,prismNat% 73000000090075,prismNat% 73000000090076,prismNat% 73000000090077]
def pay0_1_52_78 : Int := Stream.word (prismNat% 73002010052078)
theorem stamp0_1_52_78 : Run route0 (trace route0 (zeros core)) core list0_1_52_78 pay0_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_52_78
end
end Thomson.Prism.Route.Spin42.After73
