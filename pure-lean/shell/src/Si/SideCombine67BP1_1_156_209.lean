import PrismRunAppend
import SideMult67BP1_1_156_182
import SideMult67BP1_1_182_209
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_1_156_209 := list1_1_156_182 ++ list1_1_182_209
def pay1_1_156_209 := summed pay1_1_156_182 pay1_1_182_209
theorem stamp1_1_156_209 : Run route1 (trace route1 (zeros core)) core list1_1_156_209 pay1_1_156_209 := Run.append stamp1_1_156_182 stamp1_1_182_209
#print axioms stamp1_1_156_209
end
end Thomson.Prism.Route.Spin42.After67B
