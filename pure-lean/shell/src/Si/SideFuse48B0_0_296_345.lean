import PrismRunAppend
import SideCol48B0_0_296_320
import SideCol48B0_0_320_345
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_296_345 := cols_0_296_320 ++ cols_0_320_345
def mass_0_296_345 := summed mass_0_296_320 mass_0_320_345
theorem proved_0_296_345 : Run g0 (trace g0 (zeros base)) base cols_0_296_345 mass_0_296_345 :=
  Run.append proved_0_296_320 proved_0_320_345
#print axioms proved_0_296_345
end
end Thomson.Prism.Route.B0.Side48
