import PrismRunAppend
import SideFuse48B0_0_197_246
import SideFuse48B0_0_246_296
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_197_296 := cols_0_197_246 ++ cols_0_246_296
def mass_0_197_296 := summed mass_0_197_246 mass_0_246_296
theorem proved_0_197_296 : Run g0 (trace g0 (zeros base)) base cols_0_197_296 mass_0_197_296 :=
  Run.append proved_0_197_246 proved_0_246_296
#print axioms proved_0_197_296
end
end Thomson.Prism.Route.B0.Side48
