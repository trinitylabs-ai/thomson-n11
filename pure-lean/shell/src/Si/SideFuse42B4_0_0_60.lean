import PrismRunAppend
import SideCol42B4_0_0_30
import SideCol42B4_0_30_60
namespace Thomson.Prism.Route.B4.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_60 := cols_0_0_30 ++ cols_0_30_60
def mass_0_0_60 := summed mass_0_0_30 mass_0_30_60
theorem proved_0_0_60 : Run g0 (trace g0 (zeros base)) base cols_0_0_60 mass_0_0_60 :=
  Run.append proved_0_0_30 proved_0_30_60
#print axioms proved_0_0_60
end
end Thomson.Prism.Route.B4.Side42
