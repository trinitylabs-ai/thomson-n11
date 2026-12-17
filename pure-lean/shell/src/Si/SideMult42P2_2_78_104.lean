import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_78_104 : List Nat := [prismNat% 42000000100078,prismNat% 42000000100079,prismNat% 42000000100080,prismNat% 42000000100081,prismNat% 42000000100082,prismNat% 42000000100083,prismNat% 42000000100084,prismNat% 42000000100085,prismNat% 42000000100086,prismNat% 42000000100087,prismNat% 42000000100088,prismNat% 42000000100089,prismNat% 42000000100090,prismNat% 42000000100091,prismNat% 42000000100092,prismNat% 42000000100093,prismNat% 42000000100094,prismNat% 42000000100095,prismNat% 42000000100096,prismNat% 42000000100097,prismNat% 42000000100098,prismNat% 42000000100099,prismNat% 42000000100100,prismNat% 42000000100101,prismNat% 42000000100102,prismNat% 42000000100103]
def pay2_2_78_104 : Int := Stream.word (prismNat% 42002022078104)
theorem stamp2_2_78_104 : Run route2 (trace route2 (zeros core)) core list2_2_78_104 pay2_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_2_78_104
end
end Thomson.Prism.Route.Spin42
