import PrismRunAppend
import SideFuse64B3_2_0_46
import SideFuse64B3_2_46_93
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_93 := cols_2_0_46 ++ cols_2_46_93
def mass_2_0_93 := summed mass_2_0_46 mass_2_46_93
theorem proved_2_0_93 : Run g2 (trace g2 (zeros base)) base cols_2_0_93 mass_2_0_93 :=
  Run.append proved_2_0_46 proved_2_46_93
#print axioms proved_2_0_93
end
end Thomson.Prism.Route.B3.Side64
