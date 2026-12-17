import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_78_104 : List Nat := [prismNat% 67000000130078,prismNat% 67000000130079,prismNat% 67000000130080,prismNat% 67000000130081,prismNat% 67000000130082,prismNat% 67000000130083,prismNat% 67000000130084,prismNat% 67000000130085,prismNat% 67000000130086,prismNat% 67000000130087,prismNat% 67000000130088,prismNat% 67000000130089,prismNat% 67000000130090,prismNat% 67000000130091,prismNat% 67000000130092,prismNat% 67000000130093,prismNat% 67000000130094,prismNat% 67000000130095,prismNat% 67000000130096,prismNat% 67000000130097,prismNat% 67000000130098,prismNat% 67000000130099,prismNat% 67000000130100,prismNat% 67000000130101,prismNat% 67000000130102,prismNat% 67000000130103]
def pay1_1_78_104 : Int := Stream.word (prismNat% 67003011078104)
theorem stamp1_1_78_104 : Run route1 (trace route1 (zeros core)) core list1_1_78_104 pay1_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_1_78_104
end
end Thomson.Prism.Route.Spin42.After67B
