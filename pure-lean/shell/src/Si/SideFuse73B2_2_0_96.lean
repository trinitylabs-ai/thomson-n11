import PrismRunAppend
import SideFuse73B2_2_0_48
import SideFuse73B2_2_48_96
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_96 := cols_2_0_48 ++ cols_2_48_96
def mass_2_0_96 := summed mass_2_0_48 mass_2_48_96
theorem proved_2_0_96 : Run g2 (trace g2 (zeros base)) base cols_2_0_96 mass_2_0_96 :=
  Run.append proved_2_0_48 proved_2_48_96
#print axioms proved_2_0_96
end
end Thomson.Prism.Route.B2.Side73
