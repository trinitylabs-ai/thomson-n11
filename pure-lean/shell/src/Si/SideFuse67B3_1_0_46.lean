import PrismRunAppend
import SideCol67B3_1_0_23
import SideCol67B3_1_23_46
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_46 := cols_1_0_23 ++ cols_1_23_46
def mass_1_0_46 := summed mass_1_0_23 mass_1_23_46
theorem proved_1_0_46 : Run g1 (trace g1 (zeros base)) base cols_1_0_46 mass_1_0_46 :=
  Run.append proved_1_0_23 proved_1_23_46
#print axioms proved_1_0_46
end
end Thomson.Prism.Route.B3.Side67
