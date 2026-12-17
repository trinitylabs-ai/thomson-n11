import PrismRunAppend
import SideFuse42B0_2_0_98
import SideFuse42B0_2_98_197
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_197 := cols_2_0_98 ++ cols_2_98_197
def mass_2_0_197 := summed mass_2_0_98 mass_2_98_197
theorem proved_2_0_197 : Run g2 (trace g2 (zeros base)) base cols_2_0_197 mass_2_0_197 :=
  Run.append proved_2_0_98 proved_2_98_197
#print axioms proved_2_0_197
end
end Thomson.Prism.Route.B0.Side42
