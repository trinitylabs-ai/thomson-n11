import PrismRunAppend
import SideFuse60B1_1_192_288
import SideFuse60B1_1_288_385
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_385 := cols_1_192_288 ++ cols_1_288_385
def mass_1_192_385 := summed mass_1_192_288 mass_1_288_385
theorem proved_1_192_385 : Run g1 (trace g1 (zeros base)) base cols_1_192_385 mass_1_192_385 :=
  Run.append proved_1_192_288 proved_1_288_385
#print axioms proved_1_192_385
end
end Thomson.Prism.Route.B1.Side60
