import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_0_26 : List Nat := [prismNat% 67000000140000,prismNat% 67000000140001,prismNat% 67000000140002,prismNat% 67000000140003,prismNat% 67000000140004,prismNat% 67000000140005,prismNat% 67000000140006,prismNat% 67000000140007,prismNat% 67000000140008,prismNat% 67000000140009,prismNat% 67000000140010,prismNat% 67000000140011,prismNat% 67000000140012,prismNat% 67000000140013,prismNat% 67000000140014,prismNat% 67000000140015,prismNat% 67000000140016,prismNat% 67000000140017,prismNat% 67000000140018,prismNat% 67000000140019,prismNat% 67000000140020,prismNat% 67000000140021,prismNat% 67000000140022,prismNat% 67000000140023,prismNat% 67000000140024,prismNat% 67000000140025]
def pay1_2_0_26 : Int := Stream.word (prismNat% 67003021000026)
theorem stamp1_2_0_26 : Run route1 (trace route1 (zeros core)) core list1_2_0_26 pay1_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_0_26
end
end Thomson.Prism.Route.Spin42.After67B
