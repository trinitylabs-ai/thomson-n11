import PrismRunAppend
import SideCol67B6_1_0_25
import SideCol67B6_1_25_50
namespace Thomson.Prism.Route.B6.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_50 := cols_1_0_25 ++ cols_1_25_50
def mass_1_0_50 := summed mass_1_0_25 mass_1_25_50
theorem proved_1_0_50 : Run g1 (trace g1 (zeros base)) base cols_1_0_50 mass_1_0_50 :=
  Run.append proved_1_0_25 proved_1_25_50
#print axioms proved_1_0_50
end
end Thomson.Prism.Route.B6.Side67
