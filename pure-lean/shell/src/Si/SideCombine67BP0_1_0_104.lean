import PrismRunAppend
import SideCombine67BP0_1_0_52
import SideCombine67BP0_1_52_104
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_0_104 := list0_1_0_52 ++ list0_1_52_104
def pay0_1_0_104 := summed pay0_1_0_52 pay0_1_52_104
theorem stamp0_1_0_104 : Run route0 (trace route0 (zeros core)) core list0_1_0_104 pay0_1_0_104 := Run.append stamp0_1_0_52 stamp0_1_52_104
#print axioms stamp0_1_0_104
end
end Thomson.Prism.Route.Spin42.After67B
