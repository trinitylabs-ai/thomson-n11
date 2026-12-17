import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_130_156 : List Nat := [prismNat% 73000000120130,prismNat% 73000000120131,prismNat% 73000000120132,prismNat% 73000000120133,prismNat% 73000000120134,prismNat% 73000000120135,prismNat% 73000000120136,prismNat% 73000000120137,prismNat% 73000000120138,prismNat% 73000000120139,prismNat% 73000000120140,prismNat% 73000000120141,prismNat% 73000000120142,prismNat% 73000000120143,prismNat% 73000000120144,prismNat% 73000000120145,prismNat% 73000000120146,prismNat% 73000000120147,prismNat% 73000000120148,prismNat% 73000000120149,prismNat% 73000000120150,prismNat% 73000000120151,prismNat% 73000000120152,prismNat% 73000000120153,prismNat% 73000000120154,prismNat% 73000000120155]
def pay1_0_130_156 : Int := Stream.word (prismNat% 73003001130156)
theorem stamp1_0_130_156 : Run route1 (trace route1 (zeros core)) core list1_0_130_156 pay1_0_130_156 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_130_156
end
end Thomson.Prism.Route.Spin42.After73B
