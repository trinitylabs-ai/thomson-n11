import PrismRunAppend
import SideCombine73BP2_2_0_104
import SideCombine73BP2_2_104_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_2_0_209 := list2_2_0_104 ++ list2_2_104_209
def pay2_2_0_209 := summed pay2_2_0_104 pay2_2_104_209
theorem stamp2_2_0_209 : Run route2 (trace route2 (zeros core)) core list2_2_0_209 pay2_2_0_209 := Run.append stamp2_2_0_104 stamp2_2_104_209
#print axioms stamp2_2_0_209
end
end Thomson.Prism.Route.Spin42.After73B
