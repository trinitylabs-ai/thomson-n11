import PrismRunAppend
import SideCol67B3_2_187_210
import SideCol67B3_2_210_233
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_187_233 := cols_2_187_210 ++ cols_2_210_233
def mass_2_187_233 := summed mass_2_187_210 mass_2_210_233
theorem proved_2_187_233 : Run g2 (trace g2 (zeros base)) base cols_2_187_233 mass_2_187_233 :=
  Run.append proved_2_187_210 proved_2_210_233
#print axioms proved_2_187_233
end
end Thomson.Prism.Route.B3.Side67
