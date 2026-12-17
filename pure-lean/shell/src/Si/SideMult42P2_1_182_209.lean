import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_182_209 : List Nat := [prismNat% 42000000090182,prismNat% 42000000090183,prismNat% 42000000090184,prismNat% 42000000090185,prismNat% 42000000090186,prismNat% 42000000090187,prismNat% 42000000090188,prismNat% 42000000090189,prismNat% 42000000090190,prismNat% 42000000090191,prismNat% 42000000090192,prismNat% 42000000090193,prismNat% 42000000090194,prismNat% 42000000090195,prismNat% 42000000090196,prismNat% 42000000090197,prismNat% 42000000090198,prismNat% 42000000090199,prismNat% 42000000090200,prismNat% 42000000090201,prismNat% 42000000090202,prismNat% 42000000090203,prismNat% 42000000090204,prismNat% 42000000090205,prismNat% 42000000090206,prismNat% 42000000090207,prismNat% 42000000090208]
def pay2_1_182_209 : Int := Stream.word (prismNat% 42002012182209)
theorem stamp2_1_182_209 : Run route2 (trace route2 (zeros core)) core list2_1_182_209 pay2_1_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_182_209
end
end Thomson.Prism.Route.Spin42
