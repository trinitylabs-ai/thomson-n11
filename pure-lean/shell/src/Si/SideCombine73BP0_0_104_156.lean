import PrismRunAppend
import SideMult73BP0_0_104_130
import SideMult73BP0_0_130_156
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_104_156 := list0_0_104_130 ++ list0_0_130_156
def pay0_0_104_156 := summed pay0_0_104_130 pay0_0_130_156
theorem stamp0_0_104_156 : Run route0 (trace route0 (zeros core)) core list0_0_104_156 pay0_0_104_156 := Run.append stamp0_0_104_130 stamp0_0_130_156
#print axioms stamp0_0_104_156
end
end Thomson.Prism.Route.Spin42.After73B
