import PrismRunAppend
import SideCol69B3_2_140_163
import SideCol69B3_2_163_187
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_140_187 := cols_2_140_163 ++ cols_2_163_187
def mass_2_140_187 := summed mass_2_140_163 mass_2_163_187
theorem proved_2_140_187 : Run g2 (trace g2 (zeros base)) base cols_2_140_187 mass_2_140_187 :=
  Run.append proved_2_140_163 proved_2_163_187
#print axioms proved_2_140_187
end
end Thomson.Prism.Route.B3.Side69
