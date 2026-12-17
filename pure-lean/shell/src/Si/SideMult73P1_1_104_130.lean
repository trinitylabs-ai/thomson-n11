import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_104_130 : List Nat := [prismNat% 73000000090104,prismNat% 73000000090105,prismNat% 73000000090106,prismNat% 73000000090107,prismNat% 73000000090108,prismNat% 73000000090109,prismNat% 73000000090110,prismNat% 73000000090111,prismNat% 73000000090112,prismNat% 73000000090113,prismNat% 73000000090114,prismNat% 73000000090115,prismNat% 73000000090116,prismNat% 73000000090117,prismNat% 73000000090118,prismNat% 73000000090119,prismNat% 73000000090120,prismNat% 73000000090121,prismNat% 73000000090122,prismNat% 73000000090123,prismNat% 73000000090124,prismNat% 73000000090125,prismNat% 73000000090126,prismNat% 73000000090127,prismNat% 73000000090128,prismNat% 73000000090129]
def pay1_1_104_130 : Int := Stream.word (prismNat% 73002011104130)
theorem stamp1_1_104_130 : Run route1 (trace route1 (zeros core)) core list1_1_104_130 pay1_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_104_130
end
end Thomson.Prism.Route.Spin42.After73
