import PrismRunAppend
import SideFuse48B2_2_96_144
import SideFuse48B2_2_144_192
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_192 := cols_2_96_144 ++ cols_2_144_192
def mass_2_96_192 := summed mass_2_96_144 mass_2_144_192
theorem proved_2_96_192 : Run g2 (trace g2 (zeros base)) base cols_2_96_192 mass_2_96_192 :=
  Run.append proved_2_96_144 proved_2_144_192
#print axioms proved_2_96_192
end
end Thomson.Prism.Route.B2.Side48
