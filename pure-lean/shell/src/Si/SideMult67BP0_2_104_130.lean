import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_104_130 : List Nat := [prismNat% 67000000140104,prismNat% 67000000140105,prismNat% 67000000140106,prismNat% 67000000140107,prismNat% 67000000140108,prismNat% 67000000140109,prismNat% 67000000140110,prismNat% 67000000140111,prismNat% 67000000140112,prismNat% 67000000140113,prismNat% 67000000140114,prismNat% 67000000140115,prismNat% 67000000140116,prismNat% 67000000140117,prismNat% 67000000140118,prismNat% 67000000140119,prismNat% 67000000140120,prismNat% 67000000140121,prismNat% 67000000140122,prismNat% 67000000140123,prismNat% 67000000140124,prismNat% 67000000140125,prismNat% 67000000140126,prismNat% 67000000140127,prismNat% 67000000140128,prismNat% 67000000140129]
def pay0_2_104_130 : Int := Stream.word (prismNat% 67003020104130)
theorem stamp0_2_104_130 : Run route0 (trace route0 (zeros core)) core list0_2_104_130 pay0_2_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_104_130
end
end Thomson.Prism.Route.Spin42.After67B
