import PrismRunAppend
import SideFuse69B3_1_93_140
import SideFuse69B3_1_140_187
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_93_187 := cols_1_93_140 ++ cols_1_140_187
def mass_1_93_187 := summed mass_1_93_140 mass_1_140_187
theorem proved_1_93_187 : Run g1 (trace g1 (zeros base)) base cols_1_93_187 mass_1_93_187 :=
  Run.append proved_1_93_140 proved_1_140_187
#print axioms proved_1_93_187
end
end Thomson.Prism.Route.B3.Side69
