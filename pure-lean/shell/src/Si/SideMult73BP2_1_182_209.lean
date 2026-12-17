import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_182_209 : List Nat := [prismNat% 73000000130182,prismNat% 73000000130183,prismNat% 73000000130184,prismNat% 73000000130185,prismNat% 73000000130186,prismNat% 73000000130187,prismNat% 73000000130188,prismNat% 73000000130189,prismNat% 73000000130190,prismNat% 73000000130191,prismNat% 73000000130192,prismNat% 73000000130193,prismNat% 73000000130194,prismNat% 73000000130195,prismNat% 73000000130196,prismNat% 73000000130197,prismNat% 73000000130198,prismNat% 73000000130199,prismNat% 73000000130200,prismNat% 73000000130201,prismNat% 73000000130202,prismNat% 73000000130203,prismNat% 73000000130204,prismNat% 73000000130205,prismNat% 73000000130206,prismNat% 73000000130207,prismNat% 73000000130208]
def pay2_1_182_209 : Int := Stream.word (prismNat% 73003012182209)
theorem stamp2_1_182_209 : Run route2 (trace route2 (zeros core)) core list2_1_182_209 pay2_1_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_182_209
end
end Thomson.Prism.Route.Spin42.After73B
