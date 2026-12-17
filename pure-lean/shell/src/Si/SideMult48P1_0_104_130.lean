import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_104_130 : List Nat := [prismNat% 48000000080104,prismNat% 48000000080105,prismNat% 48000000080106,prismNat% 48000000080107,prismNat% 48000000080108,prismNat% 48000000080109,prismNat% 48000000080110,prismNat% 48000000080111,prismNat% 48000000080112,prismNat% 48000000080113,prismNat% 48000000080114,prismNat% 48000000080115,prismNat% 48000000080116,prismNat% 48000000080117,prismNat% 48000000080118,prismNat% 48000000080119,prismNat% 48000000080120,prismNat% 48000000080121,prismNat% 48000000080122,prismNat% 48000000080123,prismNat% 48000000080124,prismNat% 48000000080125,prismNat% 48000000080126,prismNat% 48000000080127,prismNat% 48000000080128,prismNat% 48000000080129]
def pay1_0_104_130 : Int := Stream.word (prismNat% 48002001104130)
theorem stamp1_0_104_130 : Run route1 (trace route1 (zeros core)) core list1_0_104_130 pay1_0_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_104_130
end
end Thomson.Prism.Route.Spin42.Late
