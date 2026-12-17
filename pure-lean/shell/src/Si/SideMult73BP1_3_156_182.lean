import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_156_182 : List Nat := [prismNat% 73000000150156,prismNat% 73000000150157,prismNat% 73000000150158,prismNat% 73000000150159,prismNat% 73000000150160,prismNat% 73000000150161,prismNat% 73000000150162,prismNat% 73000000150163,prismNat% 73000000150164,prismNat% 73000000150165,prismNat% 73000000150166,prismNat% 73000000150167,prismNat% 73000000150168,prismNat% 73000000150169,prismNat% 73000000150170,prismNat% 73000000150171,prismNat% 73000000150172,prismNat% 73000000150173,prismNat% 73000000150174,prismNat% 73000000150175,prismNat% 73000000150176,prismNat% 73000000150177,prismNat% 73000000150178,prismNat% 73000000150179,prismNat% 73000000150180,prismNat% 73000000150181]
def pay1_3_156_182 : Int := Stream.word (prismNat% 73003031156182)
theorem stamp1_3_156_182 : Run route1 (trace route1 (zeros core)) core list1_3_156_182 pay1_3_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_156_182
end
end Thomson.Prism.Route.Spin42.After73B
