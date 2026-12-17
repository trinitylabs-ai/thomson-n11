import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_52_78 : List Nat := [prismNat% 60000000090052,prismNat% 60000000090053,prismNat% 60000000090054,prismNat% 60000000090055,prismNat% 60000000090056,prismNat% 60000000090057,prismNat% 60000000090058,prismNat% 60000000090059,prismNat% 60000000090060,prismNat% 60000000090061,prismNat% 60000000090062,prismNat% 60000000090063,prismNat% 60000000090064,prismNat% 60000000090065,prismNat% 60000000090066,prismNat% 60000000090067,prismNat% 60000000090068,prismNat% 60000000090069,prismNat% 60000000090070,prismNat% 60000000090071,prismNat% 60000000090072,prismNat% 60000000090073,prismNat% 60000000090074,prismNat% 60000000090075,prismNat% 60000000090076,prismNat% 60000000090077]
def pay0_1_52_78 : Int := Stream.word (prismNat% 60002010052078)
theorem stamp0_1_52_78 : Run route0 (trace route0 (zeros core)) core list0_1_52_78 pay0_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_52_78
end
end Thomson.Prism.Route.Spin42.After60
