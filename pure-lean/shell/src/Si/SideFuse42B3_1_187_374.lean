import PrismRunAppend
import SideFuse42B3_1_187_280
import SideFuse42B3_1_280_374
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_187_374 := cols_1_187_280 ++ cols_1_280_374
def mass_1_187_374 := summed mass_1_187_280 mass_1_280_374
theorem proved_1_187_374 : Run g1 (trace g1 (zeros base)) base cols_1_187_374 mass_1_187_374 :=
  Run.append proved_1_187_280 proved_1_280_374
#print axioms proved_1_187_374
end
end Thomson.Prism.Route.B3.Side42
