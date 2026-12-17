import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_26_52 : List Nat := [prismNat% 73000000110026,prismNat% 73000000110027,prismNat% 73000000110028,prismNat% 73000000110029,prismNat% 73000000110030,prismNat% 73000000110031,prismNat% 73000000110032,prismNat% 73000000110033,prismNat% 73000000110034,prismNat% 73000000110035,prismNat% 73000000110036,prismNat% 73000000110037,prismNat% 73000000110038,prismNat% 73000000110039,prismNat% 73000000110040,prismNat% 73000000110041,prismNat% 73000000110042,prismNat% 73000000110043,prismNat% 73000000110044,prismNat% 73000000110045,prismNat% 73000000110046,prismNat% 73000000110047,prismNat% 73000000110048,prismNat% 73000000110049,prismNat% 73000000110050,prismNat% 73000000110051]
def pay1_3_26_52 : Int := Stream.word (prismNat% 73002031026052)
theorem stamp1_3_26_52 : Run route1 (trace route1 (zeros core)) core list1_3_26_52 pay1_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_26_52
end
end Thomson.Prism.Route.Spin42.After73
