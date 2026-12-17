import PrismRunAppend
import SideFuse73B0_0_0_49
import SideFuse73B0_0_49_98
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_98 := cols_0_0_49 ++ cols_0_49_98
def mass_0_0_98 := summed mass_0_0_49 mass_0_49_98
theorem proved_0_0_98 : Run g0 (trace g0 (zeros base)) base cols_0_0_98 mass_0_0_98 :=
  Run.append proved_0_0_49 proved_0_49_98
#print axioms proved_0_0_98
end
end Thomson.Prism.Route.B0.Side73
