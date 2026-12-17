import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_0_26 : List Nat := [prismNat% 48000000080000,prismNat% 48000000080001,prismNat% 48000000080002,prismNat% 48000000080003,prismNat% 48000000080004,prismNat% 48000000080005,prismNat% 48000000080006,prismNat% 48000000080007,prismNat% 48000000080008,prismNat% 48000000080009,prismNat% 48000000080010,prismNat% 48000000080011,prismNat% 48000000080012,prismNat% 48000000080013,prismNat% 48000000080014,prismNat% 48000000080015,prismNat% 48000000080016,prismNat% 48000000080017,prismNat% 48000000080018,prismNat% 48000000080019,prismNat% 48000000080020,prismNat% 48000000080021,prismNat% 48000000080022,prismNat% 48000000080023,prismNat% 48000000080024,prismNat% 48000000080025]
def pay1_0_0_26 : Int := Stream.word (prismNat% 48002001000026)
theorem stamp1_0_0_26 : Run route1 (trace route1 (zeros core)) core list1_0_0_26 pay1_0_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_0_26
end
end Thomson.Prism.Route.Spin42.Late
