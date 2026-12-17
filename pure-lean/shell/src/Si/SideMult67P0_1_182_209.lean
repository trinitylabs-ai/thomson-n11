import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_182_209 : List Nat := [prismNat% 67000000090182,prismNat% 67000000090183,prismNat% 67000000090184,prismNat% 67000000090185,prismNat% 67000000090186,prismNat% 67000000090187,prismNat% 67000000090188,prismNat% 67000000090189,prismNat% 67000000090190,prismNat% 67000000090191,prismNat% 67000000090192,prismNat% 67000000090193,prismNat% 67000000090194,prismNat% 67000000090195,prismNat% 67000000090196,prismNat% 67000000090197,prismNat% 67000000090198,prismNat% 67000000090199,prismNat% 67000000090200,prismNat% 67000000090201,prismNat% 67000000090202,prismNat% 67000000090203,prismNat% 67000000090204,prismNat% 67000000090205,prismNat% 67000000090206,prismNat% 67000000090207,prismNat% 67000000090208]
def pay0_1_182_209 : Int := Stream.word (prismNat% 67002010182209)
theorem stamp0_1_182_209 : Run route0 (trace route0 (zeros core)) core list0_1_182_209 pay0_1_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_182_209
end
end Thomson.Prism.Route.Spin42.After67
