import PrismRunAppend
import SideCol64B1_0_288_312
import SideCol64B1_0_312_336
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_288_336 := cols_0_288_312 ++ cols_0_312_336
def mass_0_288_336 := summed mass_0_288_312 mass_0_312_336
theorem proved_0_288_336 : Run g0 (trace g0 (zeros base)) base cols_0_288_336 mass_0_288_336 :=
  Run.append proved_0_288_312 proved_0_312_336
#print axioms proved_0_288_336
end
end Thomson.Prism.Route.B1.Side64
