import PrismRunAppend
import SideFuse67B2_0_192_288
import SideFuse67B2_0_288_385
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_192_385 := cols_0_192_288 ++ cols_0_288_385
def mass_0_192_385 := summed mass_0_192_288 mass_0_288_385
theorem proved_0_192_385 : Run g0 (trace g0 (zeros base)) base cols_0_192_385 mass_0_192_385 :=
  Run.append proved_0_192_288 proved_0_288_385
#print axioms proved_0_192_385
end
end Thomson.Prism.Route.B2.Side67
