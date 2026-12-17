import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_182_209 : List Nat := [prismNat% 73000000140182,prismNat% 73000000140183,prismNat% 73000000140184,prismNat% 73000000140185,prismNat% 73000000140186,prismNat% 73000000140187,prismNat% 73000000140188,prismNat% 73000000140189,prismNat% 73000000140190,prismNat% 73000000140191,prismNat% 73000000140192,prismNat% 73000000140193,prismNat% 73000000140194,prismNat% 73000000140195,prismNat% 73000000140196,prismNat% 73000000140197,prismNat% 73000000140198,prismNat% 73000000140199,prismNat% 73000000140200,prismNat% 73000000140201,prismNat% 73000000140202,prismNat% 73000000140203,prismNat% 73000000140204,prismNat% 73000000140205,prismNat% 73000000140206,prismNat% 73000000140207,prismNat% 73000000140208]
def pay0_2_182_209 : Int := Stream.word (prismNat% 73003020182209)
theorem stamp0_2_182_209 : Run route0 (trace route0 (zeros core)) core list0_2_182_209 pay0_2_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_182_209
end
end Thomson.Prism.Route.Spin42.After73B
