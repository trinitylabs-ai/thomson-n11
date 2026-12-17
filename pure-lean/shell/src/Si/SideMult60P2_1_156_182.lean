import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_156_182 : List Nat := [prismNat% 60000000090156,prismNat% 60000000090157,prismNat% 60000000090158,prismNat% 60000000090159,prismNat% 60000000090160,prismNat% 60000000090161,prismNat% 60000000090162,prismNat% 60000000090163,prismNat% 60000000090164,prismNat% 60000000090165,prismNat% 60000000090166,prismNat% 60000000090167,prismNat% 60000000090168,prismNat% 60000000090169,prismNat% 60000000090170,prismNat% 60000000090171,prismNat% 60000000090172,prismNat% 60000000090173,prismNat% 60000000090174,prismNat% 60000000090175,prismNat% 60000000090176,prismNat% 60000000090177,prismNat% 60000000090178,prismNat% 60000000090179,prismNat% 60000000090180,prismNat% 60000000090181]
def pay2_1_156_182 : Int := Stream.word (prismNat% 60002012156182)
theorem stamp2_1_156_182 : Run route2 (trace route2 (zeros core)) core list2_1_156_182 pay2_1_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_156_182
end
end Thomson.Prism.Route.Spin42.After60
