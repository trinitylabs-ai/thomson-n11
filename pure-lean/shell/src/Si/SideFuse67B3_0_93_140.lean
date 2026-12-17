import PrismRunAppend
import SideCol67B3_0_93_116
import SideCol67B3_0_116_140
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_93_140 := cols_0_93_116 ++ cols_0_116_140
def mass_0_93_140 := summed mass_0_93_116 mass_0_116_140
theorem proved_0_93_140 : Run g0 (trace g0 (zeros base)) base cols_0_93_140 mass_0_93_140 :=
  Run.append proved_0_93_116 proved_0_116_140
#print axioms proved_0_93_140
end
end Thomson.Prism.Route.B3.Side67
