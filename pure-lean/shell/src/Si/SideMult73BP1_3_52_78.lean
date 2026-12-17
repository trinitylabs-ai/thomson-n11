import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_52_78 : List Nat := [prismNat% 73000000150052,prismNat% 73000000150053,prismNat% 73000000150054,prismNat% 73000000150055,prismNat% 73000000150056,prismNat% 73000000150057,prismNat% 73000000150058,prismNat% 73000000150059,prismNat% 73000000150060,prismNat% 73000000150061,prismNat% 73000000150062,prismNat% 73000000150063,prismNat% 73000000150064,prismNat% 73000000150065,prismNat% 73000000150066,prismNat% 73000000150067,prismNat% 73000000150068,prismNat% 73000000150069,prismNat% 73000000150070,prismNat% 73000000150071,prismNat% 73000000150072,prismNat% 73000000150073,prismNat% 73000000150074,prismNat% 73000000150075,prismNat% 73000000150076,prismNat% 73000000150077]
def pay1_3_52_78 : Int := Stream.word (prismNat% 73003031052078)
theorem stamp1_3_52_78 : Run route1 (trace route1 (zeros core)) core list1_3_52_78 pay1_3_52_78 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_52_78
end
end Thomson.Prism.Route.Spin42.After73B
