import PrismRunAppend
import SideCol69B0_0_246_271
import SideCol69B0_0_271_296
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_246_296 := cols_0_246_271 ++ cols_0_271_296
def mass_0_246_296 := summed mass_0_246_271 mass_0_271_296
theorem proved_0_246_296 : Run g0 (trace g0 (zeros base)) base cols_0_246_296 mass_0_246_296 :=
  Run.append proved_0_246_271 proved_0_271_296
#print axioms proved_0_246_296
end
end Thomson.Prism.Route.B0.Side69
