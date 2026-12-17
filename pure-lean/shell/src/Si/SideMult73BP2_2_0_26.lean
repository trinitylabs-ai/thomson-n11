import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_0_26 : List Nat := [prismNat% 73000000140000,prismNat% 73000000140001,prismNat% 73000000140002,prismNat% 73000000140003,prismNat% 73000000140004,prismNat% 73000000140005,prismNat% 73000000140006,prismNat% 73000000140007,prismNat% 73000000140008,prismNat% 73000000140009,prismNat% 73000000140010,prismNat% 73000000140011,prismNat% 73000000140012,prismNat% 73000000140013,prismNat% 73000000140014,prismNat% 73000000140015,prismNat% 73000000140016,prismNat% 73000000140017,prismNat% 73000000140018,prismNat% 73000000140019,prismNat% 73000000140020,prismNat% 73000000140021,prismNat% 73000000140022,prismNat% 73000000140023,prismNat% 73000000140024,prismNat% 73000000140025]
def pay2_2_0_26 : Int := Stream.word (prismNat% 73003022000026)
theorem stamp2_2_0_26 : Run route2 (trace route2 (zeros core)) core list2_2_0_26 pay2_2_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_0_26
end
end Thomson.Prism.Route.Spin42.After73B
