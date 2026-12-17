import PrismRunAppend
import SideCombine69BP1_0_0_52
import SideCombine69BP1_0_52_104
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_0_0_104 := list1_0_0_52 ++ list1_0_52_104
def pay1_0_0_104 := summed pay1_0_0_52 pay1_0_52_104
theorem stamp1_0_0_104 : Run route1 (trace route1 (zeros core)) core list1_0_0_104 pay1_0_0_104 := Run.append stamp1_0_0_52 stamp1_0_52_104
#print axioms stamp1_0_0_104
end
end Thomson.Prism.Route.Spin42.After69B
