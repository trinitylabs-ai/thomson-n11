import PrismRunAppend
import SideMult73BP1_3_104_130
import SideMult73BP1_3_130_156
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_104_156 := list1_3_104_130 ++ list1_3_130_156
def pay1_3_104_156 := summed pay1_3_104_130 pay1_3_130_156
theorem stamp1_3_104_156 : Run route1 (trace route1 (zeros core)) core list1_3_104_156 pay1_3_104_156 := Run.append stamp1_3_104_130 stamp1_3_130_156
#print axioms stamp1_3_104_156
end
end Thomson.Prism.Route.Spin42.After73B
