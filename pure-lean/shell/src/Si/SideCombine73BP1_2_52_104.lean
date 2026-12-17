import PrismRunAppend
import SideMult73BP1_2_52_78
import SideMult73BP1_2_78_104
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_52_104 := list1_2_52_78 ++ list1_2_78_104
def pay1_2_52_104 := summed pay1_2_52_78 pay1_2_78_104
theorem stamp1_2_52_104 : Run route1 (trace route1 (zeros core)) core list1_2_52_104 pay1_2_52_104 := Run.append stamp1_2_52_78 stamp1_2_78_104
#print axioms stamp1_2_52_104
end
end Thomson.Prism.Route.Spin42.After73B
