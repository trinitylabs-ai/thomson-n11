import PrismRunAppend
import SideCombine69BP2_2_0_52
import SideCombine69BP2_2_52_104
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_0_104 := list2_2_0_52 ++ list2_2_52_104
def pay2_2_0_104 := summed pay2_2_0_52 pay2_2_52_104
theorem stamp2_2_0_104 : Run route2 (trace route2 (zeros core)) core list2_2_0_104 pay2_2_0_104 := Run.append stamp2_2_0_52 stamp2_2_52_104
#print axioms stamp2_2_0_104
end
end Thomson.Prism.Route.Spin42.After69B
