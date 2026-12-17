import PrismRunAppend
import SideCol48B0_1_296_320
import SideCol48B0_1_320_345
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_296_345 := cols_1_296_320 ++ cols_1_320_345
def mass_1_296_345 := summed mass_1_296_320 mass_1_320_345
theorem proved_1_296_345 : Run g1 (trace g1 (zeros base)) base cols_1_296_345 mass_1_296_345 :=
  Run.append proved_1_296_320 proved_1_320_345
#print axioms proved_1_296_345
end
end Thomson.Prism.Route.B0.Side48
