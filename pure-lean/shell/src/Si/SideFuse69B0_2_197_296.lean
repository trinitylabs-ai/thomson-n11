import PrismRunAppend
import SideFuse69B0_2_197_246
import SideFuse69B0_2_246_296
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_197_296 := cols_2_197_246 ++ cols_2_246_296
def mass_2_197_296 := summed mass_2_197_246 mass_2_246_296
theorem proved_2_197_296 : Run g2 (trace g2 (zeros base)) base cols_2_197_296 mass_2_197_296 :=
  Run.append proved_2_197_246 proved_2_246_296
#print axioms proved_2_197_296
end
end Thomson.Prism.Route.B0.Side69
