import PrismRunAppend
import SideCombine73BP0_3_104_156
import SideCombine73BP0_3_156_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_104_209 := list0_3_104_156 ++ list0_3_156_209
def pay0_3_104_209 := summed pay0_3_104_156 pay0_3_156_209
theorem stamp0_3_104_209 : Run route0 (trace route0 (zeros core)) core list0_3_104_209 pay0_3_104_209 := Run.append stamp0_3_104_156 stamp0_3_156_209
#print axioms stamp0_3_104_209
end
end Thomson.Prism.Route.Spin42.After73B
