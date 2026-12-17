import PrismRunAppend
import SideCol42B3_2_0_23
import SideCol42B3_2_23_46
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_46 := cols_2_0_23 ++ cols_2_23_46
def mass_2_0_46 := summed mass_2_0_23 mass_2_23_46
theorem proved_2_0_46 : Run g2 (trace g2 (zeros base)) base cols_2_0_46 mass_2_0_46 :=
  Run.append proved_2_0_23 proved_2_23_46
#print axioms proved_2_0_46
end
end Thomson.Prism.Route.B3.Side42
