import PrismRunAppend
import SideFuse73B3_1_0_46
import SideFuse73B3_1_46_93
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_93 := cols_1_0_46 ++ cols_1_46_93
def mass_1_0_93 := summed mass_1_0_46 mass_1_46_93
theorem proved_1_0_93 : Run g1 (trace g1 (zeros base)) base cols_1_0_93 mass_1_0_93 :=
  Run.append proved_1_0_46 proved_1_46_93
#print axioms proved_1_0_93
end
end Thomson.Prism.Route.B3.Side73
