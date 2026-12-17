import PrismRunAppend
import SideCol69B0_1_98_122
import SideCol69B0_1_122_147
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_98_147 := cols_1_98_122 ++ cols_1_122_147
def mass_1_98_147 := summed mass_1_98_122 mass_1_122_147
theorem proved_1_98_147 : Run g1 (trace g1 (zeros base)) base cols_1_98_147 mass_1_98_147 :=
  Run.append proved_1_98_122 proved_1_122_147
#print axioms proved_1_98_147
end
end Thomson.Prism.Route.B0.Side69
