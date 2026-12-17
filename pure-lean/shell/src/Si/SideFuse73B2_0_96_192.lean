import PrismRunAppend
import SideFuse73B2_0_96_144
import SideFuse73B2_0_144_192
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_96_192 := cols_0_96_144 ++ cols_0_144_192
def mass_0_96_192 := summed mass_0_96_144 mass_0_144_192
theorem proved_0_96_192 : Run g0 (trace g0 (zeros base)) base cols_0_96_192 mass_0_96_192 :=
  Run.append proved_0_96_144 proved_0_144_192
#print axioms proved_0_96_192
end
end Thomson.Prism.Route.B2.Side73
