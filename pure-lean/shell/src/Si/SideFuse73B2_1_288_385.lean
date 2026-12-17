import PrismRunAppend
import SideFuse73B2_1_288_336
import SideFuse73B2_1_336_385
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_288_385 := cols_1_288_336 ++ cols_1_336_385
def mass_1_288_385 := summed mass_1_288_336 mass_1_336_385
theorem proved_1_288_385 : Run g1 (trace g1 (zeros base)) base cols_1_288_385 mass_1_288_385 :=
  Run.append proved_1_288_336 proved_1_336_385
#print axioms proved_1_288_385
end
end Thomson.Prism.Route.B2.Side73
