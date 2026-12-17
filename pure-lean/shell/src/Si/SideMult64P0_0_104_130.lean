import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_104_130 : List Nat := [prismNat% 64000000080104,prismNat% 64000000080105,prismNat% 64000000080106,prismNat% 64000000080107,prismNat% 64000000080108,prismNat% 64000000080109,prismNat% 64000000080110,prismNat% 64000000080111,prismNat% 64000000080112,prismNat% 64000000080113,prismNat% 64000000080114,prismNat% 64000000080115,prismNat% 64000000080116,prismNat% 64000000080117,prismNat% 64000000080118,prismNat% 64000000080119,prismNat% 64000000080120,prismNat% 64000000080121,prismNat% 64000000080122,prismNat% 64000000080123,prismNat% 64000000080124,prismNat% 64000000080125,prismNat% 64000000080126,prismNat% 64000000080127,prismNat% 64000000080128,prismNat% 64000000080129]
def pay0_0_104_130 : Int := Stream.word (prismNat% 64002000104130)
theorem stamp0_0_104_130 : Run route0 (trace route0 (zeros core)) core list0_0_104_130 pay0_0_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_104_130
end
end Thomson.Prism.Route.Spin42.After64
