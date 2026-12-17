import PrismRunAppend
import SideCol69B1_0_96_120
import SideCol69B1_0_120_144
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_96_144 := cols_0_96_120 ++ cols_0_120_144
def mass_0_96_144 := summed mass_0_96_120 mass_0_120_144
theorem proved_0_96_144 : Run g0 (trace g0 (zeros base)) base cols_0_96_144 mass_0_96_144 :=
  Run.append proved_0_96_120 proved_0_120_144
#print axioms proved_0_96_144
end
end Thomson.Prism.Route.B1.Side69
