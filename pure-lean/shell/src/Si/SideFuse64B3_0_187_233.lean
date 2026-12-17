import PrismRunAppend
import SideCol64B3_0_187_210
import SideCol64B3_0_210_233
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_187_233 := cols_0_187_210 ++ cols_0_210_233
def mass_0_187_233 := summed mass_0_187_210 mass_0_210_233
theorem proved_0_187_233 : Run g0 (trace g0 (zeros base)) base cols_0_187_233 mass_0_187_233 :=
  Run.append proved_0_187_210 proved_0_210_233
#print axioms proved_0_187_233
end
end Thomson.Prism.Route.B3.Side64
