import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_78_104 : List Nat := [prismNat% 67000000120078,prismNat% 67000000120079,prismNat% 67000000120080,prismNat% 67000000120081,prismNat% 67000000120082,prismNat% 67000000120083,prismNat% 67000000120084,prismNat% 67000000120085,prismNat% 67000000120086,prismNat% 67000000120087,prismNat% 67000000120088,prismNat% 67000000120089,prismNat% 67000000120090,prismNat% 67000000120091,prismNat% 67000000120092,prismNat% 67000000120093,prismNat% 67000000120094,prismNat% 67000000120095,prismNat% 67000000120096,prismNat% 67000000120097,prismNat% 67000000120098,prismNat% 67000000120099,prismNat% 67000000120100,prismNat% 67000000120101,prismNat% 67000000120102,prismNat% 67000000120103]
def pay1_0_78_104 : Int := Stream.word (prismNat% 67003001078104)
theorem stamp1_0_78_104 : Run route1 (trace route1 (zeros core)) core list1_0_78_104 pay1_0_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_0_78_104
end
end Thomson.Prism.Route.Spin42.After67B
