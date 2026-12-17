import PrismRunAppend
import SideCol60B0_1_246_271
import SideCol60B0_1_271_296
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_246_296 := cols_1_246_271 ++ cols_1_271_296
def mass_1_246_296 := summed mass_1_246_271 mass_1_271_296
theorem proved_1_246_296 : Run g1 (trace g1 (zeros base)) base cols_1_246_296 mass_1_246_296 :=
  Run.append proved_1_246_271 proved_1_271_296
#print axioms proved_1_246_296
end
end Thomson.Prism.Route.B0.Side60
