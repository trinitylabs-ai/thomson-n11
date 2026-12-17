import PrismRunAppend
import SideCol42B5_2_0_25
import SideCol42B5_2_25_50
namespace Thomson.Prism.Route.B5.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_50 := cols_2_0_25 ++ cols_2_25_50
def mass_2_0_50 := summed mass_2_0_25 mass_2_25_50
theorem proved_2_0_50 : Run g2 (trace g2 (zeros base)) base cols_2_0_50 mass_2_0_50 :=
  Run.append proved_2_0_25 proved_2_25_50
#print axioms proved_2_0_50
end
end Thomson.Prism.Route.B5.Side42
