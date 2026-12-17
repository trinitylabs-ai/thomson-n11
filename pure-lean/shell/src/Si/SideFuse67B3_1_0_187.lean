import PrismRunAppend
import SideFuse67B3_1_0_93
import SideFuse67B3_1_93_187
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_187 := cols_1_0_93 ++ cols_1_93_187
def mass_1_0_187 := summed mass_1_0_93 mass_1_93_187
theorem proved_1_0_187 : Run g1 (trace g1 (zeros base)) base cols_1_0_187 mass_1_0_187 :=
  Run.append proved_1_0_93 proved_1_93_187
#print axioms proved_1_0_187
end
end Thomson.Prism.Route.B3.Side67
