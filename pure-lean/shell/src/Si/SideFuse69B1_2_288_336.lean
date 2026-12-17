import PrismRunAppend
import SideCol69B1_2_288_312
import SideCol69B1_2_312_336
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_288_336 := cols_2_288_312 ++ cols_2_312_336
def mass_2_288_336 := summed mass_2_288_312 mass_2_312_336
theorem proved_2_288_336 : Run g2 (trace g2 (zeros base)) base cols_2_288_336 mass_2_288_336 :=
  Run.append proved_2_288_312 proved_2_312_336
#print axioms proved_2_288_336
end
end Thomson.Prism.Route.B1.Side69
