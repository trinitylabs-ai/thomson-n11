import PrismRunAppend
import SideFuse60B3_2_187_280
import SideFuse60B3_2_280_374
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_187_374 := cols_2_187_280 ++ cols_2_280_374
def mass_2_187_374 := summed mass_2_187_280 mass_2_280_374
theorem proved_2_187_374 : Run g2 (trace g2 (zeros base)) base cols_2_187_374 mass_2_187_374 :=
  Run.append proved_2_187_280 proved_2_280_374
#print axioms proved_2_187_374
end
end Thomson.Prism.Route.B3.Side60
