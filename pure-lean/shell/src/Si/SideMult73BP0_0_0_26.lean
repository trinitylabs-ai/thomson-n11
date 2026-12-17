import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_0_26 : List Nat := [prismNat% 73000000120000,prismNat% 73000000120001,prismNat% 73000000120002,prismNat% 73000000120003,prismNat% 73000000120004,prismNat% 73000000120005,prismNat% 73000000120006,prismNat% 73000000120007,prismNat% 73000000120008,prismNat% 73000000120009,prismNat% 73000000120010,prismNat% 73000000120011,prismNat% 73000000120012,prismNat% 73000000120013,prismNat% 73000000120014,prismNat% 73000000120015,prismNat% 73000000120016,prismNat% 73000000120017,prismNat% 73000000120018,prismNat% 73000000120019,prismNat% 73000000120020,prismNat% 73000000120021,prismNat% 73000000120022,prismNat% 73000000120023,prismNat% 73000000120024,prismNat% 73000000120025]
def pay0_0_0_26 : Int := Stream.word (prismNat% 73003000000026)
theorem stamp0_0_0_26 : Run route0 (trace route0 (zeros core)) core list0_0_0_26 pay0_0_0_26 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_0_26
end
end Thomson.Prism.Route.Spin42.After73B
