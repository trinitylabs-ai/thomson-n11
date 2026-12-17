import PrismRunAppend
import SideFuse69B0_0_98_147
import SideFuse69B0_0_147_197
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_98_197 := cols_0_98_147 ++ cols_0_147_197
def mass_0_98_197 := summed mass_0_98_147 mass_0_147_197
theorem proved_0_98_197 : Run g0 (trace g0 (zeros base)) base cols_0_98_197 mass_0_98_197 :=
  Run.append proved_0_98_147 proved_0_147_197
#print axioms proved_0_98_197
end
end Thomson.Prism.Route.B0.Side69
