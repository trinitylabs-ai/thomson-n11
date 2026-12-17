import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_182_209 : List Nat := [prismNat% 60000000090182,prismNat% 60000000090183,prismNat% 60000000090184,prismNat% 60000000090185,prismNat% 60000000090186,prismNat% 60000000090187,prismNat% 60000000090188,prismNat% 60000000090189,prismNat% 60000000090190,prismNat% 60000000090191,prismNat% 60000000090192,prismNat% 60000000090193,prismNat% 60000000090194,prismNat% 60000000090195,prismNat% 60000000090196,prismNat% 60000000090197,prismNat% 60000000090198,prismNat% 60000000090199,prismNat% 60000000090200,prismNat% 60000000090201,prismNat% 60000000090202,prismNat% 60000000090203,prismNat% 60000000090204,prismNat% 60000000090205,prismNat% 60000000090206,prismNat% 60000000090207,prismNat% 60000000090208]
def pay1_1_182_209 : Int := Stream.word (prismNat% 60002011182209)
theorem stamp1_1_182_209 : Run route1 (trace route1 (zeros core)) core list1_1_182_209 pay1_1_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_182_209
end
end Thomson.Prism.Route.Spin42.After60
