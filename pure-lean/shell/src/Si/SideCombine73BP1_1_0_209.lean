import PrismRunAppend
import SideCombine73BP1_1_0_104
import SideCombine73BP1_1_104_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_0_209 := list1_1_0_104 ++ list1_1_104_209
def pay1_1_0_209 := summed pay1_1_0_104 pay1_1_104_209
theorem stamp1_1_0_209 : Run route1 (trace route1 (zeros core)) core list1_1_0_209 pay1_1_0_209 := Run.append stamp1_1_0_104 stamp1_1_104_209
#print axioms stamp1_1_0_209
end
end Thomson.Prism.Route.Spin42.After73B
