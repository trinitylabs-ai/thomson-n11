import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_156_182 : List Nat := [prismNat% 64000000090156,prismNat% 64000000090157,prismNat% 64000000090158,prismNat% 64000000090159,prismNat% 64000000090160,prismNat% 64000000090161,prismNat% 64000000090162,prismNat% 64000000090163,prismNat% 64000000090164,prismNat% 64000000090165,prismNat% 64000000090166,prismNat% 64000000090167,prismNat% 64000000090168,prismNat% 64000000090169,prismNat% 64000000090170,prismNat% 64000000090171,prismNat% 64000000090172,prismNat% 64000000090173,prismNat% 64000000090174,prismNat% 64000000090175,prismNat% 64000000090176,prismNat% 64000000090177,prismNat% 64000000090178,prismNat% 64000000090179,prismNat% 64000000090180,prismNat% 64000000090181]
def pay2_1_156_182 : Int := Stream.word (prismNat% 64002012156182)
theorem stamp2_1_156_182 : Run route2 (trace route2 (zeros core)) core list2_1_156_182 pay2_1_156_182 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_156_182
end
end Thomson.Prism.Route.Spin42.After64
