import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_26_52 : List Nat := [prismNat% 73000000120026,prismNat% 73000000120027,prismNat% 73000000120028,prismNat% 73000000120029,prismNat% 73000000120030,prismNat% 73000000120031,prismNat% 73000000120032,prismNat% 73000000120033,prismNat% 73000000120034,prismNat% 73000000120035,prismNat% 73000000120036,prismNat% 73000000120037,prismNat% 73000000120038,prismNat% 73000000120039,prismNat% 73000000120040,prismNat% 73000000120041,prismNat% 73000000120042,prismNat% 73000000120043,prismNat% 73000000120044,prismNat% 73000000120045,prismNat% 73000000120046,prismNat% 73000000120047,prismNat% 73000000120048,prismNat% 73000000120049,prismNat% 73000000120050,prismNat% 73000000120051]
def pay0_0_26_52 : Int := Stream.word (prismNat% 73003000026052)
theorem stamp0_0_26_52 : Run route0 (trace route0 (zeros core)) core list0_0_26_52 pay0_0_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_26_52
end
end Thomson.Prism.Route.Spin42.After73B
