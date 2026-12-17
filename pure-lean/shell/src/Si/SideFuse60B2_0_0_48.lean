import PrismRunAppend
import SideCol60B2_0_0_24
import SideCol60B2_0_24_48
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_48 := cols_0_0_24 ++ cols_0_24_48
def mass_0_0_48 := summed mass_0_0_24 mass_0_24_48
theorem proved_0_0_48 : Run g0 (trace g0 (zeros base)) base cols_0_0_48 mass_0_0_48 :=
  Run.append proved_0_0_24 proved_0_24_48
#print axioms proved_0_0_48
end
end Thomson.Prism.Route.B2.Side60
