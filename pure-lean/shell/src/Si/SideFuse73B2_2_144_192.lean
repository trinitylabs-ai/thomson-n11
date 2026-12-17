import PrismRunAppend
import SideCol73B2_2_144_168
import SideCol73B2_2_168_192
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_192 := cols_2_144_168 ++ cols_2_168_192
def mass_2_144_192 := summed mass_2_144_168 mass_2_168_192
theorem proved_2_144_192 : Run g2 (trace g2 (zeros base)) base cols_2_144_192 mass_2_144_192 :=
  Run.append proved_2_144_168 proved_2_168_192
#print axioms proved_2_144_192
end
end Thomson.Prism.Route.B2.Side73
