import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_182_209 : List Nat := [prismNat% 73000000090182,prismNat% 73000000090183,prismNat% 73000000090184,prismNat% 73000000090185,prismNat% 73000000090186,prismNat% 73000000090187,prismNat% 73000000090188,prismNat% 73000000090189,prismNat% 73000000090190,prismNat% 73000000090191,prismNat% 73000000090192,prismNat% 73000000090193,prismNat% 73000000090194,prismNat% 73000000090195,prismNat% 73000000090196,prismNat% 73000000090197,prismNat% 73000000090198,prismNat% 73000000090199,prismNat% 73000000090200,prismNat% 73000000090201,prismNat% 73000000090202,prismNat% 73000000090203,prismNat% 73000000090204,prismNat% 73000000090205,prismNat% 73000000090206,prismNat% 73000000090207,prismNat% 73000000090208]
def pay0_1_182_209 : Int := Stream.word (prismNat% 73002010182209)
theorem stamp0_1_182_209 : Run route0 (trace route0 (zeros core)) core list0_1_182_209 pay0_1_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_182_209
end
end Thomson.Prism.Route.Spin42.After73
