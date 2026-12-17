import PrismRunAppend
import SideFuse73B3_1_187_233
import SideFuse73B3_1_233_280
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_187_280 := cols_1_187_233 ++ cols_1_233_280
def mass_1_187_280 := summed mass_1_187_233 mass_1_233_280
theorem proved_1_187_280 : Run g1 (trace g1 (zeros base)) base cols_1_187_280 mass_1_187_280 :=
  Run.append proved_1_187_233 proved_1_233_280
#print axioms proved_1_187_280
end
end Thomson.Prism.Route.B3.Side73
