import PrismRunAppend
import SideFuse67B2_1_0_48
import SideFuse67B2_1_48_96
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_96 := cols_1_0_48 ++ cols_1_48_96
def mass_1_0_96 := summed mass_1_0_48 mass_1_48_96
theorem proved_1_0_96 : Run g1 (trace g1 (zeros base)) base cols_1_0_96 mass_1_0_96 :=
  Run.append proved_1_0_48 proved_1_48_96
#print axioms proved_1_0_96
end
end Thomson.Prism.Route.B2.Side67
