import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_0_26 : List Nat := [prismNat% 60000000080000,prismNat% 60000000080001,prismNat% 60000000080002,prismNat% 60000000080003,prismNat% 60000000080004,prismNat% 60000000080005,prismNat% 60000000080006,prismNat% 60000000080007,prismNat% 60000000080008,prismNat% 60000000080009,prismNat% 60000000080010,prismNat% 60000000080011,prismNat% 60000000080012,prismNat% 60000000080013,prismNat% 60000000080014,prismNat% 60000000080015,prismNat% 60000000080016,prismNat% 60000000080017,prismNat% 60000000080018,prismNat% 60000000080019,prismNat% 60000000080020,prismNat% 60000000080021,prismNat% 60000000080022,prismNat% 60000000080023,prismNat% 60000000080024,prismNat% 60000000080025]
def pay0_0_0_26 : Int := Stream.word (prismNat% 60002000000026)
theorem stamp0_0_0_26 : Run route0 (trace route0 (zeros core)) core list0_0_0_26 pay0_0_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_0_26
end
end Thomson.Prism.Route.Spin42.After60
