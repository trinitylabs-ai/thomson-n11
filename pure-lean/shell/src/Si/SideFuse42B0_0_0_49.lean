import PrismRunAppend
import SideCol42B0_0_0_24
import SideCol42B0_0_24_49
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_49 := cols_0_0_24 ++ cols_0_24_49
def mass_0_0_49 := summed mass_0_0_24 mass_0_24_49
theorem proved_0_0_49 : Run g0 (trace g0 (zeros base)) base cols_0_0_49 mass_0_0_49 :=
  Run.append proved_0_0_24 proved_0_24_49
#print axioms proved_0_0_49
end
end Thomson.Prism.Route.B0.Side42
