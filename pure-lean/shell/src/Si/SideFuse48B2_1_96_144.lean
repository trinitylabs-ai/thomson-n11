import PrismRunAppend
import SideCol48B2_1_96_120
import SideCol48B2_1_120_144
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_144 := cols_1_96_120 ++ cols_1_120_144
def mass_1_96_144 := summed mass_1_96_120 mass_1_120_144
theorem proved_1_96_144 : Run g1 (trace g1 (zeros base)) base cols_1_96_144 mass_1_96_144 :=
  Run.append proved_1_96_120 proved_1_120_144
#print axioms proved_1_96_144
end
end Thomson.Prism.Route.B2.Side48
