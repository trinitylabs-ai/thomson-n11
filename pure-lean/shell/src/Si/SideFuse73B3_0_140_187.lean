import PrismRunAppend
import SideCol73B3_0_140_163
import SideCol73B3_0_163_187
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_140_187 := cols_0_140_163 ++ cols_0_163_187
def mass_0_140_187 := summed mass_0_140_163 mass_0_163_187
theorem proved_0_140_187 : Run g0 (trace g0 (zeros base)) base cols_0_140_187 mass_0_140_187 :=
  Run.append proved_0_140_163 proved_0_163_187
#print axioms proved_0_140_187
end
end Thomson.Prism.Route.B3.Side73
