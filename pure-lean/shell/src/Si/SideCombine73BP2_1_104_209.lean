import PrismRunAppend
import SideCombine73BP2_1_104_156
import SideCombine73BP2_1_156_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_104_209 := list2_1_104_156 ++ list2_1_156_209
def pay2_1_104_209 := summed pay2_1_104_156 pay2_1_156_209
theorem stamp2_1_104_209 : Run route2 (trace route2 (zeros core)) core list2_1_104_209 pay2_1_104_209 := Run.append stamp2_1_104_156 stamp2_1_156_209
#print axioms stamp2_1_104_209
end
end Thomson.Prism.Route.Spin42.After73B
