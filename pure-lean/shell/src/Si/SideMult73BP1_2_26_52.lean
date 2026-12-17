import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_26_52 : List Nat := [prismNat% 73000000140026,prismNat% 73000000140027,prismNat% 73000000140028,prismNat% 73000000140029,prismNat% 73000000140030,prismNat% 73000000140031,prismNat% 73000000140032,prismNat% 73000000140033,prismNat% 73000000140034,prismNat% 73000000140035,prismNat% 73000000140036,prismNat% 73000000140037,prismNat% 73000000140038,prismNat% 73000000140039,prismNat% 73000000140040,prismNat% 73000000140041,prismNat% 73000000140042,prismNat% 73000000140043,prismNat% 73000000140044,prismNat% 73000000140045,prismNat% 73000000140046,prismNat% 73000000140047,prismNat% 73000000140048,prismNat% 73000000140049,prismNat% 73000000140050,prismNat% 73000000140051]
def pay1_2_26_52 : Int := Stream.word (prismNat% 73003021026052)
theorem stamp1_2_26_52 : Run route1 (trace route1 (zeros core)) core list1_2_26_52 pay1_2_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_26_52
end
end Thomson.Prism.Route.Spin42.After73B
