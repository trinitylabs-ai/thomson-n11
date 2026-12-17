import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_182_209 : List Nat := [prismNat% 42000000080182,prismNat% 42000000080183,prismNat% 42000000080184,prismNat% 42000000080185,prismNat% 42000000080186,prismNat% 42000000080187,prismNat% 42000000080188,prismNat% 42000000080189,prismNat% 42000000080190,prismNat% 42000000080191,prismNat% 42000000080192,prismNat% 42000000080193,prismNat% 42000000080194,prismNat% 42000000080195,prismNat% 42000000080196,prismNat% 42000000080197,prismNat% 42000000080198,prismNat% 42000000080199,prismNat% 42000000080200,prismNat% 42000000080201,prismNat% 42000000080202,prismNat% 42000000080203,prismNat% 42000000080204,prismNat% 42000000080205,prismNat% 42000000080206,prismNat% 42000000080207,prismNat% 42000000080208]
def pay1_0_182_209 : Int := Stream.word (prismNat% 42002001182209)
theorem stamp1_0_182_209 : Run route1 (trace route1 (zeros core)) core list1_0_182_209 pay1_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_182_209
end
end Thomson.Prism.Route.Spin42
