import PrismRunAppend
import SideCol64B0_0_98_122
import SideCol64B0_0_122_147
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_98_147 := cols_0_98_122 ++ cols_0_122_147
def mass_0_98_147 := summed mass_0_98_122 mass_0_122_147
theorem proved_0_98_147 : Run g0 (trace g0 (zeros base)) base cols_0_98_147 mass_0_98_147 :=
  Run.append proved_0_98_122 proved_0_122_147
#print axioms proved_0_98_147
end
end Thomson.Prism.Route.B0.Side64
