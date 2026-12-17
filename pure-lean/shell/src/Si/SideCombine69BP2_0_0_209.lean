import PrismRunAppend
import SideCombine69BP2_0_0_104
import SideCombine69BP2_0_104_209
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_0_209 := list2_0_0_104 ++ list2_0_104_209
def pay2_0_0_209 := summed pay2_0_0_104 pay2_0_104_209
theorem stamp2_0_0_209 : Run route2 (trace route2 (zeros core)) core list2_0_0_209 pay2_0_0_209 := Run.append stamp2_0_0_104 stamp2_0_104_209
#print axioms stamp2_0_0_209
end
end Thomson.Prism.Route.Spin42.After69B
