import PrismRunAppend
import SideMult69BP0_2_0_26
import SideMult69BP0_2_26_52
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_0_52 := list0_2_0_26 ++ list0_2_26_52
def pay0_2_0_52 := summed pay0_2_0_26 pay0_2_26_52
theorem stamp0_2_0_52 : Run route0 (trace route0 (zeros core)) core list0_2_0_52 pay0_2_0_52 := Run.append stamp0_2_0_26 stamp0_2_26_52
#print axioms stamp0_2_0_52
end
end Thomson.Prism.Route.Spin42.After69B
