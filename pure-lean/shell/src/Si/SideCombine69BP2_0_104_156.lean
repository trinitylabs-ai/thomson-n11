import PrismRunAppend
import SideMult69BP2_0_104_130
import SideMult69BP2_0_130_156
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_104_156 := list2_0_104_130 ++ list2_0_130_156
def pay2_0_104_156 := summed pay2_0_104_130 pay2_0_130_156
theorem stamp2_0_104_156 : Run route2 (trace route2 (zeros core)) core list2_0_104_156 pay2_0_104_156 := Run.append stamp2_0_104_130 stamp2_0_130_156
#print axioms stamp2_0_104_156
end
end Thomson.Prism.Route.Spin42.After69B
