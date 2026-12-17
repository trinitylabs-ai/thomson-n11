import PrismRunAppend
import SideFuse69B0_0_0_197
import SideFuse69B0_0_197_395
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_395 := cols_0_0_197 ++ cols_0_197_395
def mass_0_0_395 := summed mass_0_0_197 mass_0_197_395
theorem proved_0_0_395 : Run g0 (trace g0 (zeros base)) base cols_0_0_395 mass_0_0_395 :=
  Run.append proved_0_0_197 proved_0_197_395
#print axioms proved_0_0_395
end
end Thomson.Prism.Route.B0.Side69
