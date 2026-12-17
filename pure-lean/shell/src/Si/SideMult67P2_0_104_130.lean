import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_104_130 : List Nat := [prismNat% 67000000080104,prismNat% 67000000080105,prismNat% 67000000080106,prismNat% 67000000080107,prismNat% 67000000080108,prismNat% 67000000080109,prismNat% 67000000080110,prismNat% 67000000080111,prismNat% 67000000080112,prismNat% 67000000080113,prismNat% 67000000080114,prismNat% 67000000080115,prismNat% 67000000080116,prismNat% 67000000080117,prismNat% 67000000080118,prismNat% 67000000080119,prismNat% 67000000080120,prismNat% 67000000080121,prismNat% 67000000080122,prismNat% 67000000080123,prismNat% 67000000080124,prismNat% 67000000080125,prismNat% 67000000080126,prismNat% 67000000080127,prismNat% 67000000080128,prismNat% 67000000080129]
def pay2_0_104_130 : Int := Stream.word (prismNat% 67002002104130)
theorem stamp2_0_104_130 : Run route2 (trace route2 (zeros core)) core list2_0_104_130 pay2_0_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_104_130
end
end Thomson.Prism.Route.Spin42.After67
