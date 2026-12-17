import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_182_209 : List Nat := [prismNat% 42000000100182,prismNat% 42000000100183,prismNat% 42000000100184,prismNat% 42000000100185,prismNat% 42000000100186,prismNat% 42000000100187,prismNat% 42000000100188,prismNat% 42000000100189,prismNat% 42000000100190,prismNat% 42000000100191,prismNat% 42000000100192,prismNat% 42000000100193,prismNat% 42000000100194,prismNat% 42000000100195,prismNat% 42000000100196,prismNat% 42000000100197,prismNat% 42000000100198,prismNat% 42000000100199,prismNat% 42000000100200,prismNat% 42000000100201,prismNat% 42000000100202,prismNat% 42000000100203,prismNat% 42000000100204,prismNat% 42000000100205,prismNat% 42000000100206,prismNat% 42000000100207,prismNat% 42000000100208]
def pay1_2_182_209 : Int := Stream.word (prismNat% 42002021182209)
theorem stamp1_2_182_209 : Run route1 (trace route1 (zeros core)) core list1_2_182_209 pay1_2_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_182_209
end
end Thomson.Prism.Route.Spin42
