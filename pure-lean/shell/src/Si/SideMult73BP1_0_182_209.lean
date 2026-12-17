import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_182_209 : List Nat := [prismNat% 73000000120182,prismNat% 73000000120183,prismNat% 73000000120184,prismNat% 73000000120185,prismNat% 73000000120186,prismNat% 73000000120187,prismNat% 73000000120188,prismNat% 73000000120189,prismNat% 73000000120190,prismNat% 73000000120191,prismNat% 73000000120192,prismNat% 73000000120193,prismNat% 73000000120194,prismNat% 73000000120195,prismNat% 73000000120196,prismNat% 73000000120197,prismNat% 73000000120198,prismNat% 73000000120199,prismNat% 73000000120200,prismNat% 73000000120201,prismNat% 73000000120202,prismNat% 73000000120203,prismNat% 73000000120204,prismNat% 73000000120205,prismNat% 73000000120206,prismNat% 73000000120207,prismNat% 73000000120208]
def pay1_0_182_209 : Int := Stream.word (prismNat% 73003001182209)
theorem stamp1_0_182_209 : Run route1 (trace route1 (zeros core)) core list1_0_182_209 pay1_0_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_182_209
end
end Thomson.Prism.Route.Spin42.After73B
