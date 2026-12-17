import PrismRunAppend
import SideMult67BP0_0_0_26
import SideMult67BP0_0_26_52
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_0_52 := list0_0_0_26 ++ list0_0_26_52
def pay0_0_0_52 := summed pay0_0_0_26 pay0_0_26_52
theorem stamp0_0_0_52 : Run route0 (trace route0 (zeros core)) core list0_0_0_52 pay0_0_0_52 := Run.append stamp0_0_0_26 stamp0_0_26_52
#print axioms stamp0_0_0_52
end
end Thomson.Prism.Route.Spin42.After67B
