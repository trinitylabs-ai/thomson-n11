import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_78_104 : List Nat := [prismNat% 73000000100078,prismNat% 73000000100079,prismNat% 73000000100080,prismNat% 73000000100081,prismNat% 73000000100082,prismNat% 73000000100083,prismNat% 73000000100084,prismNat% 73000000100085,prismNat% 73000000100086,prismNat% 73000000100087,prismNat% 73000000100088,prismNat% 73000000100089,prismNat% 73000000100090,prismNat% 73000000100091,prismNat% 73000000100092,prismNat% 73000000100093,prismNat% 73000000100094,prismNat% 73000000100095,prismNat% 73000000100096,prismNat% 73000000100097,prismNat% 73000000100098,prismNat% 73000000100099,prismNat% 73000000100100,prismNat% 73000000100101,prismNat% 73000000100102,prismNat% 73000000100103]
def pay1_2_78_104 : Int := Stream.word (prismNat% 73002021078104)
theorem stamp1_2_78_104 : Run route1 (trace route1 (zeros core)) core list1_2_78_104 pay1_2_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_78_104
end
end Thomson.Prism.Route.Spin42.After73
