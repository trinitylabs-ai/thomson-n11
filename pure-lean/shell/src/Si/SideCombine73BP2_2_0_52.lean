import PrismRunAppend
import SideMult73BP2_2_0_26
import SideMult73BP2_2_26_52
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_0_52 := list2_2_0_26 ++ list2_2_26_52
def pay2_2_0_52 := summed pay2_2_0_26 pay2_2_26_52
theorem stamp2_2_0_52 : Run route2 (trace route2 (zeros core)) core list2_2_0_52 pay2_2_0_52 := Run.append stamp2_2_0_26 stamp2_2_26_52
#print axioms stamp2_2_0_52
end
end Thomson.Prism.Route.Spin42.After73B
