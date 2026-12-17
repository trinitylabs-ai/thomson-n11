import PrismRunAppend
import SideFuse69B3_0_93_140
import SideFuse69B3_0_140_187
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_93_187 := cols_0_93_140 ++ cols_0_140_187
def mass_0_93_187 := summed mass_0_93_140 mass_0_140_187
theorem proved_0_93_187 : Run g0 (trace g0 (zeros base)) base cols_0_93_187 mass_0_93_187 :=
  Run.append proved_0_93_140 proved_0_140_187
#print axioms proved_0_93_187
end
end Thomson.Prism.Route.B3.Side69
