import PrismRunAppend
import SideFuse69B0_2_197_296
import SideFuse69B0_2_296_395
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_197_395 := cols_2_197_296 ++ cols_2_296_395
def mass_2_197_395 := summed mass_2_197_296 mass_2_296_395
theorem proved_2_197_395 : Run g2 (trace g2 (zeros base)) base cols_2_197_395 mass_2_197_395 :=
  Run.append proved_2_197_296 proved_2_296_395
#print axioms proved_2_197_395
end
end Thomson.Prism.Route.B0.Side69
