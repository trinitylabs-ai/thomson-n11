import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_78_104 : List Nat := [prismNat% 48000000100078,prismNat% 48000000100079,prismNat% 48000000100080,prismNat% 48000000100081,prismNat% 48000000100082,prismNat% 48000000100083,prismNat% 48000000100084,prismNat% 48000000100085,prismNat% 48000000100086,prismNat% 48000000100087,prismNat% 48000000100088,prismNat% 48000000100089,prismNat% 48000000100090,prismNat% 48000000100091,prismNat% 48000000100092,prismNat% 48000000100093,prismNat% 48000000100094,prismNat% 48000000100095,prismNat% 48000000100096,prismNat% 48000000100097,prismNat% 48000000100098,prismNat% 48000000100099,prismNat% 48000000100100,prismNat% 48000000100101,prismNat% 48000000100102,prismNat% 48000000100103]
def pay1_2_78_104 : Int := Stream.word (prismNat% 48002021078104)
theorem stamp1_2_78_104 : Run route1 (trace route1 (zeros core)) core list1_2_78_104 pay1_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_78_104
end
end Thomson.Prism.Route.Spin42.Late
