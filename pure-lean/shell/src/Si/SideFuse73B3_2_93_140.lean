import PrismRunAppend
import SideCol73B3_2_93_116
import SideCol73B3_2_116_140
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_93_140 := cols_2_93_116 ++ cols_2_116_140
def mass_2_93_140 := summed mass_2_93_116 mass_2_116_140
theorem proved_2_93_140 : Run g2 (trace g2 (zeros base)) base cols_2_93_140 mass_2_93_140 :=
  Run.append proved_2_93_116 proved_2_116_140
#print axioms proved_2_93_140
end
end Thomson.Prism.Route.B3.Side73
