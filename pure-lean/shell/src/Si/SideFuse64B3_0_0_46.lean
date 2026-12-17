import PrismRunAppend
import SideCol64B3_0_0_23
import SideCol64B3_0_23_46
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_46 := cols_0_0_23 ++ cols_0_23_46
def mass_0_0_46 := summed mass_0_0_23 mass_0_23_46
theorem proved_0_0_46 : Run g0 (trace g0 (zeros base)) base cols_0_0_46 mass_0_0_46 :=
  Run.append proved_0_0_23 proved_0_23_46
#print axioms proved_0_0_46
end
end Thomson.Prism.Route.B3.Side64
