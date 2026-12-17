import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_104_130 : List Nat := [prismNat% 60000000090104,prismNat% 60000000090105,prismNat% 60000000090106,prismNat% 60000000090107,prismNat% 60000000090108,prismNat% 60000000090109,prismNat% 60000000090110,prismNat% 60000000090111,prismNat% 60000000090112,prismNat% 60000000090113,prismNat% 60000000090114,prismNat% 60000000090115,prismNat% 60000000090116,prismNat% 60000000090117,prismNat% 60000000090118,prismNat% 60000000090119,prismNat% 60000000090120,prismNat% 60000000090121,prismNat% 60000000090122,prismNat% 60000000090123,prismNat% 60000000090124,prismNat% 60000000090125,prismNat% 60000000090126,prismNat% 60000000090127,prismNat% 60000000090128,prismNat% 60000000090129]
def pay0_1_104_130 : Int := Stream.word (prismNat% 60002010104130)
theorem stamp0_1_104_130 : Run route0 (trace route0 (zeros core)) core list0_1_104_130 pay0_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_104_130
end
end Thomson.Prism.Route.Spin42.After60
