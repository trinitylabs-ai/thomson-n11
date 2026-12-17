import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_182_209 : List Nat := [prismNat% 48000000080182,prismNat% 48000000080183,prismNat% 48000000080184,prismNat% 48000000080185,prismNat% 48000000080186,prismNat% 48000000080187,prismNat% 48000000080188,prismNat% 48000000080189,prismNat% 48000000080190,prismNat% 48000000080191,prismNat% 48000000080192,prismNat% 48000000080193,prismNat% 48000000080194,prismNat% 48000000080195,prismNat% 48000000080196,prismNat% 48000000080197,prismNat% 48000000080198,prismNat% 48000000080199,prismNat% 48000000080200,prismNat% 48000000080201,prismNat% 48000000080202,prismNat% 48000000080203,prismNat% 48000000080204,prismNat% 48000000080205,prismNat% 48000000080206,prismNat% 48000000080207,prismNat% 48000000080208]
def pay1_0_182_209 : Int := Stream.word (prismNat% 48002001182209)
theorem stamp1_0_182_209 : Run route1 (trace route1 (zeros core)) core list1_0_182_209 pay1_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_182_209
end
end Thomson.Prism.Route.Spin42.Late
