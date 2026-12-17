import PrismRunAppend
import SideCol42B1_0_48_72
import SideCol42B1_0_72_96
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_48_96 := cols_0_48_72 ++ cols_0_72_96
def mass_0_48_96 := summed mass_0_48_72 mass_0_72_96
theorem proved_0_48_96 : Run g0 (trace g0 (zeros base)) base cols_0_48_96 mass_0_48_96 :=
  Run.append proved_0_48_72 proved_0_72_96
#print axioms proved_0_48_96
end
end Thomson.Prism.Route.B1.Side42
