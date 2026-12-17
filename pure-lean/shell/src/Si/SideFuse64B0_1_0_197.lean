import PrismRunAppend
import SideFuse64B0_1_0_98
import SideFuse64B0_1_98_197
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_197 := cols_1_0_98 ++ cols_1_98_197
def mass_1_0_197 := summed mass_1_0_98 mass_1_98_197
theorem proved_1_0_197 : Run g1 (trace g1 (zeros base)) base cols_1_0_197 mass_1_0_197 :=
  Run.append proved_1_0_98 proved_1_98_197
#print axioms proved_1_0_197
end
end Thomson.Prism.Route.B0.Side64
