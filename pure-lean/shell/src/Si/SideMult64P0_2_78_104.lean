import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_78_104 : List Nat := [prismNat% 64000000100078,prismNat% 64000000100079,prismNat% 64000000100080,prismNat% 64000000100081,prismNat% 64000000100082,prismNat% 64000000100083,prismNat% 64000000100084,prismNat% 64000000100085,prismNat% 64000000100086,prismNat% 64000000100087,prismNat% 64000000100088,prismNat% 64000000100089,prismNat% 64000000100090,prismNat% 64000000100091,prismNat% 64000000100092,prismNat% 64000000100093,prismNat% 64000000100094,prismNat% 64000000100095,prismNat% 64000000100096,prismNat% 64000000100097,prismNat% 64000000100098,prismNat% 64000000100099,prismNat% 64000000100100,prismNat% 64000000100101,prismNat% 64000000100102,prismNat% 64000000100103]
def pay0_2_78_104 : Int := Stream.word (prismNat% 64002020078104)
theorem stamp0_2_78_104 : Run route0 (trace route0 (zeros core)) core list0_2_78_104 pay0_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_2_78_104
end
end Thomson.Prism.Route.Spin42.After64
