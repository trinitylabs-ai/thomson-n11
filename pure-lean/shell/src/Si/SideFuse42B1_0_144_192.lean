import PrismRunAppend
import SideCol42B1_0_144_168
import SideCol42B1_0_168_192
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_144_192 := cols_0_144_168 ++ cols_0_168_192
def mass_0_144_192 := summed mass_0_144_168 mass_0_168_192
theorem proved_0_144_192 : Run g0 (trace g0 (zeros base)) base cols_0_144_192 mass_0_144_192 :=
  Run.append proved_0_144_168 proved_0_168_192
#print axioms proved_0_144_192
end
end Thomson.Prism.Route.B1.Side42
