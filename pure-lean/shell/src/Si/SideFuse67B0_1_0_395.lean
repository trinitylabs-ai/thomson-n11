import PrismRunAppend
import SideFuse67B0_1_0_197
import SideFuse67B0_1_197_395
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_395 := cols_1_0_197 ++ cols_1_197_395
def mass_1_0_395 := summed mass_1_0_197 mass_1_197_395
theorem proved_1_0_395 : Run g1 (trace g1 (zeros base)) base cols_1_0_395 mass_1_0_395 :=
  Run.append proved_1_0_197 proved_1_197_395
#print axioms proved_1_0_395
end
end Thomson.Prism.Route.B0.Side67
