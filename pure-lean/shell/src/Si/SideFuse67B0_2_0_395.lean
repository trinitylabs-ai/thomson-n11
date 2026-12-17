import PrismRunAppend
import SideFuse67B0_2_0_197
import SideFuse67B0_2_197_395
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_395 := cols_2_0_197 ++ cols_2_197_395
def mass_2_0_395 := summed mass_2_0_197 mass_2_197_395
theorem proved_2_0_395 : Run g2 (trace g2 (zeros base)) base cols_2_0_395 mass_2_0_395 :=
  Run.append proved_2_0_197 proved_2_197_395
#print axioms proved_2_0_395
end
end Thomson.Prism.Route.B0.Side67
