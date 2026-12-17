import PrismRunAppend
import SideCol64B0_2_246_271
import SideCol64B0_2_271_296
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_246_296 := cols_2_246_271 ++ cols_2_271_296
def mass_2_246_296 := summed mass_2_246_271 mass_2_271_296
theorem proved_2_246_296 : Run g2 (trace g2 (zeros base)) base cols_2_246_296 mass_2_246_296 :=
  Run.append proved_2_246_271 proved_2_271_296
#print axioms proved_2_246_296
end
end Thomson.Prism.Route.B0.Side64
