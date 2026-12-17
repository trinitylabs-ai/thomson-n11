import PrismRunAppend
import SideMult73BP0_3_52_78
import SideMult73BP0_3_78_104
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_52_104 := list0_3_52_78 ++ list0_3_78_104
def pay0_3_52_104 := summed pay0_3_52_78 pay0_3_78_104
theorem stamp0_3_52_104 : Run route0 (trace route0 (zeros core)) core list0_3_52_104 pay0_3_52_104 := Run.append stamp0_3_52_78 stamp0_3_78_104
#print axioms stamp0_3_52_104
end
end Thomson.Prism.Route.Spin42.After73B
