import PrismRunAppend
import SideFuse48B3_0_0_187
import SideFuse48B3_0_187_374
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_374 := cols_0_0_187 ++ cols_0_187_374
def mass_0_0_374 := summed mass_0_0_187 mass_0_187_374
theorem proved_0_0_374 : Run g0 (trace g0 (zeros base)) base cols_0_0_374 mass_0_0_374 :=
  Run.append proved_0_0_187 proved_0_187_374
#print axioms proved_0_0_374
end
end Thomson.Prism.Route.B3.Side48
