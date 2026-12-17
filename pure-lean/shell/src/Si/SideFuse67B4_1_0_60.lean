import PrismRunAppend
import SideCol67B4_1_0_30
import SideCol67B4_1_30_60
namespace Thomson.Prism.Route.B4.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_60 := cols_1_0_30 ++ cols_1_30_60
def mass_1_0_60 := summed mass_1_0_30 mass_1_30_60
theorem proved_1_0_60 : Run g1 (trace g1 (zeros base)) base cols_1_0_60 mass_1_0_60 :=
  Run.append proved_1_0_30 proved_1_30_60
#print axioms proved_1_0_60
end
end Thomson.Prism.Route.B4.Side67
