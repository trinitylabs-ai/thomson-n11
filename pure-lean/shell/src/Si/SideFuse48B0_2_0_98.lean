import PrismRunAppend
import SideFuse48B0_2_0_49
import SideFuse48B0_2_49_98
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_98 := cols_2_0_49 ++ cols_2_49_98
def mass_2_0_98 := summed mass_2_0_49 mass_2_49_98
theorem proved_2_0_98 : Run g2 (trace g2 (zeros base)) base cols_2_0_98 mass_2_0_98 :=
  Run.append proved_2_0_49 proved_2_49_98
#print axioms proved_2_0_98
end
end Thomson.Prism.Route.B0.Side48
