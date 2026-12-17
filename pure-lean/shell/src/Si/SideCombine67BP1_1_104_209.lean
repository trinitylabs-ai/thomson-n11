import PrismRunAppend
import SideCombine67BP1_1_104_156
import SideCombine67BP1_1_156_209
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_104_209 := list1_1_104_156 ++ list1_1_156_209
def pay1_1_104_209 := summed pay1_1_104_156 pay1_1_156_209
theorem stamp1_1_104_209 : Run route1 (trace route1 (zeros core)) core list1_1_104_209 pay1_1_104_209 := Run.append stamp1_1_104_156 stamp1_1_156_209
#print axioms stamp1_1_104_209
end
end Thomson.Prism.Route.Spin42.After67B
