import PrismRunAppend
import SideFuse60B1_1_96_144
import SideFuse60B1_1_144_192
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_192 := cols_1_96_144 ++ cols_1_144_192
def mass_1_96_192 := summed mass_1_96_144 mass_1_144_192
theorem proved_1_96_192 : Run g1 (trace g1 (zeros base)) base cols_1_96_192 mass_1_96_192 :=
  Run.append proved_1_96_144 proved_1_144_192
#print axioms proved_1_96_192
end
end Thomson.Prism.Route.B1.Side60
