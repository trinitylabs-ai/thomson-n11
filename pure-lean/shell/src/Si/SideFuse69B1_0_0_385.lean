import PrismRunAppend
import SideFuse69B1_0_0_192
import SideFuse69B1_0_192_385
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_385 := cols_0_0_192 ++ cols_0_192_385
def mass_0_0_385 := summed mass_0_0_192 mass_0_192_385
theorem proved_0_0_385 : Run g0 (trace g0 (zeros base)) base cols_0_0_385 mass_0_0_385 :=
  Run.append proved_0_0_192 proved_0_192_385
#print axioms proved_0_0_385
end
end Thomson.Prism.Route.B1.Side69
