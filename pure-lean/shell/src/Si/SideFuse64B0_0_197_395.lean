import PrismRunAppend
import SideFuse64B0_0_197_296
import SideFuse64B0_0_296_395
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_197_395 := cols_0_197_296 ++ cols_0_296_395
def mass_0_197_395 := summed mass_0_197_296 mass_0_296_395
theorem proved_0_197_395 : Run g0 (trace g0 (zeros base)) base cols_0_197_395 mass_0_197_395 :=
  Run.append proved_0_197_296 proved_0_296_395
#print axioms proved_0_197_395
end
end Thomson.Prism.Route.B0.Side64
