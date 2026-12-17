import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_52_78 : List Nat := [prismNat% 42000000090052,prismNat% 42000000090053,prismNat% 42000000090054,prismNat% 42000000090055,prismNat% 42000000090056,prismNat% 42000000090057,prismNat% 42000000090058,prismNat% 42000000090059,prismNat% 42000000090060,prismNat% 42000000090061,prismNat% 42000000090062,prismNat% 42000000090063,prismNat% 42000000090064,prismNat% 42000000090065,prismNat% 42000000090066,prismNat% 42000000090067,prismNat% 42000000090068,prismNat% 42000000090069,prismNat% 42000000090070,prismNat% 42000000090071,prismNat% 42000000090072,prismNat% 42000000090073,prismNat% 42000000090074,prismNat% 42000000090075,prismNat% 42000000090076,prismNat% 42000000090077]
def pay1_1_52_78 : Int := Stream.word (prismNat% 42002011052078)
theorem stamp1_1_52_78 : Run route1 (trace route1 (zeros core)) core list1_1_52_78 pay1_1_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_52_78
end
end Thomson.Prism.Route.Spin42
