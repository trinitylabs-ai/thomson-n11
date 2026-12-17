import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_182_209 : List Nat := [prismNat% 67000000100182,prismNat% 67000000100183,prismNat% 67000000100184,prismNat% 67000000100185,prismNat% 67000000100186,prismNat% 67000000100187,prismNat% 67000000100188,prismNat% 67000000100189,prismNat% 67000000100190,prismNat% 67000000100191,prismNat% 67000000100192,prismNat% 67000000100193,prismNat% 67000000100194,prismNat% 67000000100195,prismNat% 67000000100196,prismNat% 67000000100197,prismNat% 67000000100198,prismNat% 67000000100199,prismNat% 67000000100200,prismNat% 67000000100201,prismNat% 67000000100202,prismNat% 67000000100203,prismNat% 67000000100204,prismNat% 67000000100205,prismNat% 67000000100206,prismNat% 67000000100207,prismNat% 67000000100208]
def pay0_2_182_209 : Int := Stream.word (prismNat% 67002020182209)
theorem stamp0_2_182_209 : Run route0 (trace route0 (zeros core)) core list0_2_182_209 pay0_2_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_182_209
end
end Thomson.Prism.Route.Spin42.After67
