import PrismRunAppend
import SideMult67BP2_0_52_78
import SideMult67BP2_0_78_104
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_52_104 := list2_0_52_78 ++ list2_0_78_104
def pay2_0_52_104 := summed pay2_0_52_78 pay2_0_78_104
theorem stamp2_0_52_104 : Run route2 (trace route2 (zeros core)) core list2_0_52_104 pay2_0_52_104 := Run.append stamp2_0_52_78 stamp2_0_78_104
#print axioms stamp2_0_52_104
end
end Thomson.Prism.Route.Spin42.After67B
