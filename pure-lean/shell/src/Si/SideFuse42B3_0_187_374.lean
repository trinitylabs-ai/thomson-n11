import PrismRunAppend
import SideFuse42B3_0_187_280
import SideFuse42B3_0_280_374
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_187_374 := cols_0_187_280 ++ cols_0_280_374
def mass_0_187_374 := summed mass_0_187_280 mass_0_280_374
theorem proved_0_187_374 : Run g0 (trace g0 (zeros base)) base cols_0_187_374 mass_0_187_374 :=
  Run.append proved_0_187_280 proved_0_280_374
#print axioms proved_0_187_374
end
end Thomson.Prism.Route.B3.Side42
