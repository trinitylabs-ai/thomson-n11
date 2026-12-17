import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_104_130 : List Nat := [prismNat% 67000000090104,prismNat% 67000000090105,prismNat% 67000000090106,prismNat% 67000000090107,prismNat% 67000000090108,prismNat% 67000000090109,prismNat% 67000000090110,prismNat% 67000000090111,prismNat% 67000000090112,prismNat% 67000000090113,prismNat% 67000000090114,prismNat% 67000000090115,prismNat% 67000000090116,prismNat% 67000000090117,prismNat% 67000000090118,prismNat% 67000000090119,prismNat% 67000000090120,prismNat% 67000000090121,prismNat% 67000000090122,prismNat% 67000000090123,prismNat% 67000000090124,prismNat% 67000000090125,prismNat% 67000000090126,prismNat% 67000000090127,prismNat% 67000000090128,prismNat% 67000000090129]
def pay0_1_104_130 : Int := Stream.word (prismNat% 67002010104130)
theorem stamp0_1_104_130 : Run route0 (trace route0 (zeros core)) core list0_1_104_130 pay0_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_104_130
end
end Thomson.Prism.Route.Spin42.After67
