import PrismRunAppend
import SideCol73B2_1_48_72
import SideCol73B2_1_72_96
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_48_96 := cols_1_48_72 ++ cols_1_72_96
def mass_1_48_96 := summed mass_1_48_72 mass_1_72_96
theorem proved_1_48_96 : Run g1 (trace g1 (zeros base)) base cols_1_48_96 mass_1_48_96 :=
  Run.append proved_1_48_72 proved_1_72_96
#print axioms proved_1_48_96
end
end Thomson.Prism.Route.B2.Side73
