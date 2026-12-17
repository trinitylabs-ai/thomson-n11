import PrismRunAppend
import SideMult67BP1_1_0_26
import SideMult67BP1_1_26_52
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_0_52 := list1_1_0_26 ++ list1_1_26_52
def pay1_1_0_52 := summed pay1_1_0_26 pay1_1_26_52
theorem stamp1_1_0_52 : Run route1 (trace route1 (zeros core)) core list1_1_0_52 pay1_1_0_52 := Run.append stamp1_1_0_26 stamp1_1_26_52
#print axioms stamp1_1_0_52
end
end Thomson.Prism.Route.Spin42.After67B
