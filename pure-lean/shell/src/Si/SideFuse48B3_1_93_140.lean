import PrismRunAppend
import SideCol48B3_1_93_116
import SideCol48B3_1_116_140
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_93_140 := cols_1_93_116 ++ cols_1_116_140
def mass_1_93_140 := summed mass_1_93_116 mass_1_116_140
theorem proved_1_93_140 : Run g1 (trace g1 (zeros base)) base cols_1_93_140 mass_1_93_140 :=
  Run.append proved_1_93_116 proved_1_116_140
#print axioms proved_1_93_140
end
end Thomson.Prism.Route.B3.Side48
