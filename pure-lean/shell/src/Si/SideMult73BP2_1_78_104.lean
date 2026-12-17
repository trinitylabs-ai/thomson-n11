import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_78_104 : List Nat := [prismNat% 73000000130078,prismNat% 73000000130079,prismNat% 73000000130080,prismNat% 73000000130081,prismNat% 73000000130082,prismNat% 73000000130083,prismNat% 73000000130084,prismNat% 73000000130085,prismNat% 73000000130086,prismNat% 73000000130087,prismNat% 73000000130088,prismNat% 73000000130089,prismNat% 73000000130090,prismNat% 73000000130091,prismNat% 73000000130092,prismNat% 73000000130093,prismNat% 73000000130094,prismNat% 73000000130095,prismNat% 73000000130096,prismNat% 73000000130097,prismNat% 73000000130098,prismNat% 73000000130099,prismNat% 73000000130100,prismNat% 73000000130101,prismNat% 73000000130102,prismNat% 73000000130103]
def pay2_1_78_104 : Int := Stream.word (prismNat% 73003012078104)
theorem stamp2_1_78_104 : Run route2 (trace route2 (zeros core)) core list2_1_78_104 pay2_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_78_104
end
end Thomson.Prism.Route.Spin42.After73B
