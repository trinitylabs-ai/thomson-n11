import PrismRunAppend
import SideCol69B1_1_144_168
import SideCol69B1_1_168_192
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_144_192 := cols_1_144_168 ++ cols_1_168_192
def mass_1_144_192 := summed mass_1_144_168 mass_1_168_192
theorem proved_1_144_192 : Run g1 (trace g1 (zeros base)) base cols_1_144_192 mass_1_144_192 :=
  Run.append proved_1_144_168 proved_1_168_192
#print axioms proved_1_144_192
end
end Thomson.Prism.Route.B1.Side69
