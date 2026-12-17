import PrismRunAppend
import SideCol48B0_2_0_24
import SideCol48B0_2_24_49
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_49 := cols_2_0_24 ++ cols_2_24_49
def mass_2_0_49 := summed mass_2_0_24 mass_2_24_49
theorem proved_2_0_49 : Run g2 (trace g2 (zeros base)) base cols_2_0_49 mass_2_0_49 :=
  Run.append proved_2_0_24 proved_2_24_49
#print axioms proved_2_0_49
end
end Thomson.Prism.Route.B0.Side48
