import PrismRunAppend
import SideFuse69B0_2_98_147
import SideFuse69B0_2_147_197
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_98_197 := cols_2_98_147 ++ cols_2_147_197
def mass_2_98_197 := summed mass_2_98_147 mass_2_147_197
theorem proved_2_98_197 : Run g2 (trace g2 (zeros base)) base cols_2_98_197 mass_2_98_197 :=
  Run.append proved_2_98_147 proved_2_147_197
#print axioms proved_2_98_197
end
end Thomson.Prism.Route.B0.Side69
