import PrismRunAppend
import SideCol64B2_1_288_312
import SideCol64B2_1_312_336
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_288_336 := cols_1_288_312 ++ cols_1_312_336
def mass_1_288_336 := summed mass_1_288_312 mass_1_312_336
theorem proved_1_288_336 : Run g1 (trace g1 (zeros base)) base cols_1_288_336 mass_1_288_336 :=
  Run.append proved_1_288_312 proved_1_312_336
#print axioms proved_1_288_336
end
end Thomson.Prism.Route.B2.Side64
