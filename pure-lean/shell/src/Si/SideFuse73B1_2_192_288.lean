import PrismRunAppend
import SideFuse73B1_2_192_240
import SideFuse73B1_2_240_288
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_288 := cols_2_192_240 ++ cols_2_240_288
def mass_2_192_288 := summed mass_2_192_240 mass_2_240_288
theorem proved_2_192_288 : Run g2 (trace g2 (zeros base)) base cols_2_192_288 mass_2_192_288 :=
  Run.append proved_2_192_240 proved_2_240_288
#print axioms proved_2_192_288
end
end Thomson.Prism.Route.B1.Side73
