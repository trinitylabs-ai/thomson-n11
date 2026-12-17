import PrismRunAppend
import SideCol42B3_1_140_163
import SideCol42B3_1_163_187
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_140_187 := cols_1_140_163 ++ cols_1_163_187
def mass_1_140_187 := summed mass_1_140_163 mass_1_163_187
theorem proved_1_140_187 : Run g1 (trace g1 (zeros base)) base cols_1_140_187 mass_1_140_187 :=
  Run.append proved_1_140_163 proved_1_163_187
#print axioms proved_1_140_187
end
end Thomson.Prism.Route.B3.Side42
