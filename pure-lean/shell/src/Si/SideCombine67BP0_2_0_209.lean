import PrismRunAppend
import SideCombine67BP0_2_0_104
import SideCombine67BP0_2_104_209
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_2_0_209 := list0_2_0_104 ++ list0_2_104_209
def pay0_2_0_209 := summed pay0_2_0_104 pay0_2_104_209
theorem stamp0_2_0_209 : Run route0 (trace route0 (zeros core)) core list0_2_0_209 pay0_2_0_209 := Run.append stamp0_2_0_104 stamp0_2_104_209
#print axioms stamp0_2_0_209
end
end Thomson.Prism.Route.Spin42.After67B
