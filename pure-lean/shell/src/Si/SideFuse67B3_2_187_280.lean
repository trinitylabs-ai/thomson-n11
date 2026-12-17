import PrismRunAppend
import SideFuse67B3_2_187_233
import SideFuse67B3_2_233_280
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_187_280 := cols_2_187_233 ++ cols_2_233_280
def mass_2_187_280 := summed mass_2_187_233 mass_2_233_280
theorem proved_2_187_280 : Run g2 (trace g2 (zeros base)) base cols_2_187_280 mass_2_187_280 :=
  Run.append proved_2_187_233 proved_2_233_280
#print axioms proved_2_187_280
end
end Thomson.Prism.Route.B3.Side67
