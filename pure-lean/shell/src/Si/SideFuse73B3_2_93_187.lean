import PrismRunAppend
import SideFuse73B3_2_93_140
import SideFuse73B3_2_140_187
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_93_187 := cols_2_93_140 ++ cols_2_140_187
def mass_2_93_187 := summed mass_2_93_140 mass_2_140_187
theorem proved_2_93_187 : Run g2 (trace g2 (zeros base)) base cols_2_93_187 mass_2_93_187 :=
  Run.append proved_2_93_140 proved_2_140_187
#print axioms proved_2_93_187
end
end Thomson.Prism.Route.B3.Side73
