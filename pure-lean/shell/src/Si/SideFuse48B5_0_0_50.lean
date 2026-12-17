import PrismRunAppend
import SideCol48B5_0_0_25
import SideCol48B5_0_25_50
namespace Thomson.Prism.Route.B5.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_50 := cols_0_0_25 ++ cols_0_25_50
def mass_0_0_50 := summed mass_0_0_25 mass_0_25_50
theorem proved_0_0_50 : Run g0 (trace g0 (zeros base)) base cols_0_0_50 mass_0_0_50 :=
  Run.append proved_0_0_25 proved_0_25_50
#print axioms proved_0_0_50
end
end Thomson.Prism.Route.B5.Side48
