import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_182_209 : List Nat := [prismNat% 67000000080182,prismNat% 67000000080183,prismNat% 67000000080184,prismNat% 67000000080185,prismNat% 67000000080186,prismNat% 67000000080187,prismNat% 67000000080188,prismNat% 67000000080189,prismNat% 67000000080190,prismNat% 67000000080191,prismNat% 67000000080192,prismNat% 67000000080193,prismNat% 67000000080194,prismNat% 67000000080195,prismNat% 67000000080196,prismNat% 67000000080197,prismNat% 67000000080198,prismNat% 67000000080199,prismNat% 67000000080200,prismNat% 67000000080201,prismNat% 67000000080202,prismNat% 67000000080203,prismNat% 67000000080204,prismNat% 67000000080205,prismNat% 67000000080206,prismNat% 67000000080207,prismNat% 67000000080208]
def pay0_0_182_209 : Int := Stream.word (prismNat% 67002000182209)
theorem stamp0_0_182_209 : Run route0 (trace route0 (zeros core)) core list0_0_182_209 pay0_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_182_209
end
end Thomson.Prism.Route.Spin42.After67
