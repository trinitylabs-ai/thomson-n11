import PrismRunAppend
import SideCol69B0_2_98_122
import SideCol69B0_2_122_147
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_98_147 := cols_2_98_122 ++ cols_2_122_147
def mass_2_98_147 := summed mass_2_98_122 mass_2_122_147
theorem proved_2_98_147 : Run g2 (trace g2 (zeros base)) base cols_2_98_147 mass_2_98_147 :=
  Run.append proved_2_98_122 proved_2_122_147
#print axioms proved_2_98_147
end
end Thomson.Prism.Route.B0.Side69
