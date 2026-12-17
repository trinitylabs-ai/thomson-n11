import PrismRunAppend
import SideFuse60B3_0_280_327
import SideFuse60B3_0_327_374
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_280_374 := cols_0_280_327 ++ cols_0_327_374
def mass_0_280_374 := summed mass_0_280_327 mass_0_327_374
theorem proved_0_280_374 : Run g0 (trace g0 (zeros base)) base cols_0_280_374 mass_0_280_374 :=
  Run.append proved_0_280_327 proved_0_327_374
#print axioms proved_0_280_374
end
end Thomson.Prism.Route.B3.Side60
