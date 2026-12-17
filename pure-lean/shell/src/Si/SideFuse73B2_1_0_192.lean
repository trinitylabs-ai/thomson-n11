import PrismRunAppend
import SideFuse73B2_1_0_96
import SideFuse73B2_1_96_192
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_192 := cols_1_0_96 ++ cols_1_96_192
def mass_1_0_192 := summed mass_1_0_96 mass_1_96_192
theorem proved_1_0_192 : Run g1 (trace g1 (zeros base)) base cols_1_0_192 mass_1_0_192 :=
  Run.append proved_1_0_96 proved_1_96_192
#print axioms proved_1_0_192
end
end Thomson.Prism.Route.B2.Side73
