import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_182_209 : List Nat := [prismNat% 64000000080182,prismNat% 64000000080183,prismNat% 64000000080184,prismNat% 64000000080185,prismNat% 64000000080186,prismNat% 64000000080187,prismNat% 64000000080188,prismNat% 64000000080189,prismNat% 64000000080190,prismNat% 64000000080191,prismNat% 64000000080192,prismNat% 64000000080193,prismNat% 64000000080194,prismNat% 64000000080195,prismNat% 64000000080196,prismNat% 64000000080197,prismNat% 64000000080198,prismNat% 64000000080199,prismNat% 64000000080200,prismNat% 64000000080201,prismNat% 64000000080202,prismNat% 64000000080203,prismNat% 64000000080204,prismNat% 64000000080205,prismNat% 64000000080206,prismNat% 64000000080207,prismNat% 64000000080208]
def pay2_0_182_209 : Int := Stream.word (prismNat% 64002002182209)
theorem stamp2_0_182_209 : Run route2 (trace route2 (zeros core)) core list2_0_182_209 pay2_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_182_209
end
end Thomson.Prism.Route.Spin42.After64
