import PrismRunAppend
import SideCol60B2_2_96_120
import SideCol60B2_2_120_144
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_144 := cols_2_96_120 ++ cols_2_120_144
def mass_2_96_144 := summed mass_2_96_120 mass_2_120_144
theorem proved_2_96_144 : Run g2 (trace g2 (zeros base)) base cols_2_96_144 mass_2_96_144 :=
  Run.append proved_2_96_120 proved_2_120_144
#print axioms proved_2_96_144
end
end Thomson.Prism.Route.B2.Side60
