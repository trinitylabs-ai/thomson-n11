import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_26_52 : List Nat := [prismNat% 73000000090026,prismNat% 73000000090027,prismNat% 73000000090028,prismNat% 73000000090029,prismNat% 73000000090030,prismNat% 73000000090031,prismNat% 73000000090032,prismNat% 73000000090033,prismNat% 73000000090034,prismNat% 73000000090035,prismNat% 73000000090036,prismNat% 73000000090037,prismNat% 73000000090038,prismNat% 73000000090039,prismNat% 73000000090040,prismNat% 73000000090041,prismNat% 73000000090042,prismNat% 73000000090043,prismNat% 73000000090044,prismNat% 73000000090045,prismNat% 73000000090046,prismNat% 73000000090047,prismNat% 73000000090048,prismNat% 73000000090049,prismNat% 73000000090050,prismNat% 73000000090051]
def pay1_1_26_52 : Int := Stream.word (prismNat% 73002011026052)
theorem stamp1_1_26_52 : Run route1 (trace route1 (zeros core)) core list1_1_26_52 pay1_1_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_26_52
end
end Thomson.Prism.Route.Spin42.After73
