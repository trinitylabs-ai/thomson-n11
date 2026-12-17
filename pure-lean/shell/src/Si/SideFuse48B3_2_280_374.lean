import PrismRunAppend
import SideFuse48B3_2_280_327
import SideFuse48B3_2_327_374
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_280_374 := cols_2_280_327 ++ cols_2_327_374
def mass_2_280_374 := summed mass_2_280_327 mass_2_327_374
theorem proved_2_280_374 : Run g2 (trace g2 (zeros base)) base cols_2_280_374 mass_2_280_374 :=
  Run.append proved_2_280_327 proved_2_327_374
#print axioms proved_2_280_374
end
end Thomson.Prism.Route.B3.Side48
