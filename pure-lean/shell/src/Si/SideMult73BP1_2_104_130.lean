import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_104_130 : List Nat := [prismNat% 73000000140104,prismNat% 73000000140105,prismNat% 73000000140106,prismNat% 73000000140107,prismNat% 73000000140108,prismNat% 73000000140109,prismNat% 73000000140110,prismNat% 73000000140111,prismNat% 73000000140112,prismNat% 73000000140113,prismNat% 73000000140114,prismNat% 73000000140115,prismNat% 73000000140116,prismNat% 73000000140117,prismNat% 73000000140118,prismNat% 73000000140119,prismNat% 73000000140120,prismNat% 73000000140121,prismNat% 73000000140122,prismNat% 73000000140123,prismNat% 73000000140124,prismNat% 73000000140125,prismNat% 73000000140126,prismNat% 73000000140127,prismNat% 73000000140128,prismNat% 73000000140129]
def pay1_2_104_130 : Int := Stream.word (prismNat% 73003021104130)
theorem stamp1_2_104_130 : Run route1 (trace route1 (zeros core)) core list1_2_104_130 pay1_2_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_104_130
end
end Thomson.Prism.Route.Spin42.After73B
