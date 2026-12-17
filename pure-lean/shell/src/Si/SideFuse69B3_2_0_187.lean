import PrismRunAppend
import SideFuse69B3_2_0_93
import SideFuse69B3_2_93_187
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_187 := cols_2_0_93 ++ cols_2_93_187
def mass_2_0_187 := summed mass_2_0_93 mass_2_93_187
theorem proved_2_0_187 : Run g2 (trace g2 (zeros base)) base cols_2_0_187 mass_2_0_187 :=
  Run.append proved_2_0_93 proved_2_93_187
#print axioms proved_2_0_187
end
end Thomson.Prism.Route.B3.Side69
