import PrismRunAppend
import SideCol69B1_1_0_24
import SideCol69B1_1_24_48
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_48 := cols_1_0_24 ++ cols_1_24_48
def mass_1_0_48 := summed mass_1_0_24 mass_1_24_48
theorem proved_1_0_48 : Run g1 (trace g1 (zeros base)) base cols_1_0_48 mass_1_0_48 :=
  Run.append proved_1_0_24 proved_1_24_48
#print axioms proved_1_0_48
end
end Thomson.Prism.Route.B1.Side69
