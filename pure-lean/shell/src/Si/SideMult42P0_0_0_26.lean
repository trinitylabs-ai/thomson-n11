import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_0_26 : List Nat := [prismNat% 42000000080000,prismNat% 42000000080001,prismNat% 42000000080002,prismNat% 42000000080003,prismNat% 42000000080004,prismNat% 42000000080005,prismNat% 42000000080006,prismNat% 42000000080007,prismNat% 42000000080008,prismNat% 42000000080009,prismNat% 42000000080010,prismNat% 42000000080011,prismNat% 42000000080012,prismNat% 42000000080013,prismNat% 42000000080014,prismNat% 42000000080015,prismNat% 42000000080016,prismNat% 42000000080017,prismNat% 42000000080018,prismNat% 42000000080019,prismNat% 42000000080020,prismNat% 42000000080021,prismNat% 42000000080022,prismNat% 42000000080023,prismNat% 42000000080024,prismNat% 42000000080025]
def pay0_0_0_26 : Int := Stream.word (prismNat% 42002000000026)
theorem stamp0_0_0_26 : Run route0 (trace route0 (zeros core)) core list0_0_0_26 pay0_0_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_0_26
end
end Thomson.Prism.Route.Spin42
