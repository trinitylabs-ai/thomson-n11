import PrismRunAppend
import SideFuse48B2_0_0_96
import SideFuse48B2_0_96_192
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_192 := cols_0_0_96 ++ cols_0_96_192
def mass_0_0_192 := summed mass_0_0_96 mass_0_96_192
theorem proved_0_0_192 : Run g0 (trace g0 (zeros base)) base cols_0_0_192 mass_0_0_192 :=
  Run.append proved_0_0_96 proved_0_96_192
#print axioms proved_0_0_192
end
end Thomson.Prism.Route.B2.Side48
