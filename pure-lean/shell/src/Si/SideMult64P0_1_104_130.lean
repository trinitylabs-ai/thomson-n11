import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_104_130 : List Nat := [prismNat% 64000000090104,prismNat% 64000000090105,prismNat% 64000000090106,prismNat% 64000000090107,prismNat% 64000000090108,prismNat% 64000000090109,prismNat% 64000000090110,prismNat% 64000000090111,prismNat% 64000000090112,prismNat% 64000000090113,prismNat% 64000000090114,prismNat% 64000000090115,prismNat% 64000000090116,prismNat% 64000000090117,prismNat% 64000000090118,prismNat% 64000000090119,prismNat% 64000000090120,prismNat% 64000000090121,prismNat% 64000000090122,prismNat% 64000000090123,prismNat% 64000000090124,prismNat% 64000000090125,prismNat% 64000000090126,prismNat% 64000000090127,prismNat% 64000000090128,prismNat% 64000000090129]
def pay0_1_104_130 : Int := Stream.word (prismNat% 64002010104130)
theorem stamp0_1_104_130 : Run route0 (trace route0 (zeros core)) core list0_1_104_130 pay0_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_104_130
end
end Thomson.Prism.Route.Spin42.After64
