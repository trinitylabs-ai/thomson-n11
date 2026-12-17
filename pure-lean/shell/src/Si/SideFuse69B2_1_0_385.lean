import PrismRunAppend
import SideFuse69B2_1_0_192
import SideFuse69B2_1_192_385
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_385 := cols_1_0_192 ++ cols_1_192_385
def mass_1_0_385 := summed mass_1_0_192 mass_1_192_385
theorem proved_1_0_385 : Run g1 (trace g1 (zeros base)) base cols_1_0_385 mass_1_0_385 :=
  Run.append proved_1_0_192 proved_1_192_385
#print axioms proved_1_0_385
end
end Thomson.Prism.Route.B2.Side69
