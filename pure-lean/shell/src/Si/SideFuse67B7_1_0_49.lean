import PrismRunAppend
import SideCol67B7_1_0_24
import SideCol67B7_1_24_49
namespace Thomson.Prism.Route.B7.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_49 := cols_1_0_24 ++ cols_1_24_49
def mass_1_0_49 := summed mass_1_0_24 mass_1_24_49
theorem proved_1_0_49 : Run g1 (trace g1 (zeros base)) base cols_1_0_49 mass_1_0_49 :=
  Run.append proved_1_0_24 proved_1_24_49
#print axioms proved_1_0_49
end
end Thomson.Prism.Route.B7.Side67
