import PrismRunAppend
import SideFuse48B3_1_0_187
import SideFuse48B3_1_187_374
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_374 := cols_1_0_187 ++ cols_1_187_374
def mass_1_0_374 := summed mass_1_0_187 mass_1_187_374
theorem proved_1_0_374 : Run g1 (trace g1 (zeros base)) base cols_1_0_374 mass_1_0_374 :=
  Run.append proved_1_0_187 proved_1_187_374
#print axioms proved_1_0_374
end
end Thomson.Prism.Route.B3.Side48
