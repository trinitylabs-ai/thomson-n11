import PrismRunAppend
import SideFuse42B3_0_0_46
import SideFuse42B3_0_46_93
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_93 := cols_0_0_46 ++ cols_0_46_93
def mass_0_0_93 := summed mass_0_0_46 mass_0_46_93
theorem proved_0_0_93 : Run g0 (trace g0 (zeros base)) base cols_0_0_93 mass_0_0_93 :=
  Run.append proved_0_0_46 proved_0_46_93
#print axioms proved_0_0_93
end
end Thomson.Prism.Route.B3.Side42
