import PrismRunAppend
import SideFuse67B2_1_192_240
import SideFuse67B2_1_240_288
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_288 := cols_1_192_240 ++ cols_1_240_288
def mass_1_192_288 := summed mass_1_192_240 mass_1_240_288
theorem proved_1_192_288 : Run g1 (trace g1 (zeros base)) base cols_1_192_288 mass_1_192_288 :=
  Run.append proved_1_192_240 proved_1_240_288
#print axioms proved_1_192_288
end
end Thomson.Prism.Route.B2.Side67
