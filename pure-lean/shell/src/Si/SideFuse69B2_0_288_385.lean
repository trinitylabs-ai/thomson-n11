import PrismRunAppend
import SideFuse69B2_0_288_336
import SideFuse69B2_0_336_385
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_288_385 := cols_0_288_336 ++ cols_0_336_385
def mass_0_288_385 := summed mass_0_288_336 mass_0_336_385
theorem proved_0_288_385 : Run g0 (trace g0 (zeros base)) base cols_0_288_385 mass_0_288_385 :=
  Run.append proved_0_288_336 proved_0_336_385
#print axioms proved_0_288_385
end
end Thomson.Prism.Route.B2.Side69
