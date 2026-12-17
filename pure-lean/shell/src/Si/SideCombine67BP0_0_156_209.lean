import PrismRunAppend
import SideMult67BP0_0_156_182
import SideMult67BP0_0_182_209
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_156_209 := list0_0_156_182 ++ list0_0_182_209
def pay0_0_156_209 := summed pay0_0_156_182 pay0_0_182_209
theorem stamp0_0_156_209 : Run route0 (trace route0 (zeros core)) core list0_0_156_209 pay0_0_156_209 := Run.append stamp0_0_156_182 stamp0_0_182_209
#print axioms stamp0_0_156_209
end
end Thomson.Prism.Route.Spin42.After67B
