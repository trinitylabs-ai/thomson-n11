import PrismRunAppend
import SideCol64B0_0_49_73
import SideCol64B0_0_73_98
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_49_98 := cols_0_49_73 ++ cols_0_73_98
def mass_0_49_98 := summed mass_0_49_73 mass_0_73_98
theorem proved_0_49_98 : Run g0 (trace g0 (zeros base)) base cols_0_49_98 mass_0_49_98 :=
  Run.append proved_0_49_73 proved_0_73_98
#print axioms proved_0_49_98
end
end Thomson.Prism.Route.B0.Side64
