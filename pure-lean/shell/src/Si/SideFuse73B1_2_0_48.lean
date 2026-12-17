import PrismRunAppend
import SideCol73B1_2_0_24
import SideCol73B1_2_24_48
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_48 := cols_2_0_24 ++ cols_2_24_48
def mass_2_0_48 := summed mass_2_0_24 mass_2_24_48
theorem proved_2_0_48 : Run g2 (trace g2 (zeros base)) base cols_2_0_48 mass_2_0_48 :=
  Run.append proved_2_0_24 proved_2_24_48
#print axioms proved_2_0_48
end
end Thomson.Prism.Route.B1.Side73
