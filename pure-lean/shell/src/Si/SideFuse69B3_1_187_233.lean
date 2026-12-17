import PrismRunAppend
import SideCol69B3_1_187_210
import SideCol69B3_1_210_233
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_187_233 := cols_1_187_210 ++ cols_1_210_233
def mass_1_187_233 := summed mass_1_187_210 mass_1_210_233
theorem proved_1_187_233 : Run g1 (trace g1 (zeros base)) base cols_1_187_233 mass_1_187_233 :=
  Run.append proved_1_187_210 proved_1_210_233
#print axioms proved_1_187_233
end
end Thomson.Prism.Route.B3.Side69
