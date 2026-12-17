import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_182_209 : List Nat := [prismNat% 60000000080182,prismNat% 60000000080183,prismNat% 60000000080184,prismNat% 60000000080185,prismNat% 60000000080186,prismNat% 60000000080187,prismNat% 60000000080188,prismNat% 60000000080189,prismNat% 60000000080190,prismNat% 60000000080191,prismNat% 60000000080192,prismNat% 60000000080193,prismNat% 60000000080194,prismNat% 60000000080195,prismNat% 60000000080196,prismNat% 60000000080197,prismNat% 60000000080198,prismNat% 60000000080199,prismNat% 60000000080200,prismNat% 60000000080201,prismNat% 60000000080202,prismNat% 60000000080203,prismNat% 60000000080204,prismNat% 60000000080205,prismNat% 60000000080206,prismNat% 60000000080207,prismNat% 60000000080208]
def pay1_0_182_209 : Int := Stream.word (prismNat% 60002001182209)
theorem stamp1_0_182_209 : Run route1 (trace route1 (zeros core)) core list1_0_182_209 pay1_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_182_209
end
end Thomson.Prism.Route.Spin42.After60
