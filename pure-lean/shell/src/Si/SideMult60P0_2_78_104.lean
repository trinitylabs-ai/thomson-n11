import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_78_104 : List Nat := [prismNat% 60000000100078,prismNat% 60000000100079,prismNat% 60000000100080,prismNat% 60000000100081,prismNat% 60000000100082,prismNat% 60000000100083,prismNat% 60000000100084,prismNat% 60000000100085,prismNat% 60000000100086,prismNat% 60000000100087,prismNat% 60000000100088,prismNat% 60000000100089,prismNat% 60000000100090,prismNat% 60000000100091,prismNat% 60000000100092,prismNat% 60000000100093,prismNat% 60000000100094,prismNat% 60000000100095,prismNat% 60000000100096,prismNat% 60000000100097,prismNat% 60000000100098,prismNat% 60000000100099,prismNat% 60000000100100,prismNat% 60000000100101,prismNat% 60000000100102,prismNat% 60000000100103]
def pay0_2_78_104 : Int := Stream.word (prismNat% 60002020078104)
theorem stamp0_2_78_104 : Run route0 (trace route0 (zeros core)) core list0_2_78_104 pay0_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_78_104
end
end Thomson.Prism.Route.Spin42.After60
