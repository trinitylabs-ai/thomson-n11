import PrismRunAppend
import SideCol42B0_2_296_320
import SideCol42B0_2_320_345
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_296_345 := cols_2_296_320 ++ cols_2_320_345
def mass_2_296_345 := summed mass_2_296_320 mass_2_320_345
theorem proved_2_296_345 : Run g2 (trace g2 (zeros base)) base cols_2_296_345 mass_2_296_345 :=
  Run.append proved_2_296_320 proved_2_320_345
#print axioms proved_2_296_345
end
end Thomson.Prism.Route.B0.Side42
