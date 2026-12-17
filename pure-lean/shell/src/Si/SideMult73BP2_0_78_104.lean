import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_78_104 : List Nat := [prismNat% 73000000120078,prismNat% 73000000120079,prismNat% 73000000120080,prismNat% 73000000120081,prismNat% 73000000120082,prismNat% 73000000120083,prismNat% 73000000120084,prismNat% 73000000120085,prismNat% 73000000120086,prismNat% 73000000120087,prismNat% 73000000120088,prismNat% 73000000120089,prismNat% 73000000120090,prismNat% 73000000120091,prismNat% 73000000120092,prismNat% 73000000120093,prismNat% 73000000120094,prismNat% 73000000120095,prismNat% 73000000120096,prismNat% 73000000120097,prismNat% 73000000120098,prismNat% 73000000120099,prismNat% 73000000120100,prismNat% 73000000120101,prismNat% 73000000120102,prismNat% 73000000120103]
def pay2_0_78_104 : Int := Stream.word (prismNat% 73003002078104)
theorem stamp2_0_78_104 : Run route2 (trace route2 (zeros core)) core list2_0_78_104 pay2_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_78_104
end
end Thomson.Prism.Route.Spin42.After73B
