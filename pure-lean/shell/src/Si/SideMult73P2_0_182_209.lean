import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_182_209 : List Nat := [prismNat% 73000000080182,prismNat% 73000000080183,prismNat% 73000000080184,prismNat% 73000000080185,prismNat% 73000000080186,prismNat% 73000000080187,prismNat% 73000000080188,prismNat% 73000000080189,prismNat% 73000000080190,prismNat% 73000000080191,prismNat% 73000000080192,prismNat% 73000000080193,prismNat% 73000000080194,prismNat% 73000000080195,prismNat% 73000000080196,prismNat% 73000000080197,prismNat% 73000000080198,prismNat% 73000000080199,prismNat% 73000000080200,prismNat% 73000000080201,prismNat% 73000000080202,prismNat% 73000000080203,prismNat% 73000000080204,prismNat% 73000000080205,prismNat% 73000000080206,prismNat% 73000000080207,prismNat% 73000000080208]
def pay2_0_182_209 : Int := Stream.word (prismNat% 73002002182209)
theorem stamp2_0_182_209 : Run route2 (trace route2 (zeros core)) core list2_0_182_209 pay2_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_182_209
end
end Thomson.Prism.Route.Spin42.After73
