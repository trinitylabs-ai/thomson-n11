import PrismRunAppend
import SideFuse69B3_0_187_233
import SideFuse69B3_0_233_280
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_187_280 := cols_0_187_233 ++ cols_0_233_280
def mass_0_187_280 := summed mass_0_187_233 mass_0_233_280
theorem proved_0_187_280 : Run g0 (trace g0 (zeros base)) base cols_0_187_280 mass_0_187_280 :=
  Run.append proved_0_187_233 proved_0_233_280
#print axioms proved_0_187_280
end
end Thomson.Prism.Route.B3.Side69
