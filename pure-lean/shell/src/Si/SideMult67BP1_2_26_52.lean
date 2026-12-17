import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_26_52 : List Nat := [prismNat% 67000000140026,prismNat% 67000000140027,prismNat% 67000000140028,prismNat% 67000000140029,prismNat% 67000000140030,prismNat% 67000000140031,prismNat% 67000000140032,prismNat% 67000000140033,prismNat% 67000000140034,prismNat% 67000000140035,prismNat% 67000000140036,prismNat% 67000000140037,prismNat% 67000000140038,prismNat% 67000000140039,prismNat% 67000000140040,prismNat% 67000000140041,prismNat% 67000000140042,prismNat% 67000000140043,prismNat% 67000000140044,prismNat% 67000000140045,prismNat% 67000000140046,prismNat% 67000000140047,prismNat% 67000000140048,prismNat% 67000000140049,prismNat% 67000000140050,prismNat% 67000000140051]
def pay1_2_26_52 : Int := Stream.word (prismNat% 67003021026052)
theorem stamp1_2_26_52 : Run route1 (trace route1 (zeros core)) core list1_2_26_52 pay1_2_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_26_52
end
end Thomson.Prism.Route.Spin42.After67B
