import PrismRunAppend
import SideFuse69B1_2_0_96
import SideFuse69B1_2_96_192
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_192 := cols_2_0_96 ++ cols_2_96_192
def mass_2_0_192 := summed mass_2_0_96 mass_2_96_192
theorem proved_2_0_192 : Run g2 (trace g2 (zeros base)) base cols_2_0_192 mass_2_0_192 :=
  Run.append proved_2_0_96 proved_2_96_192
#print axioms proved_2_0_192
end
end Thomson.Prism.Route.B1.Side69
