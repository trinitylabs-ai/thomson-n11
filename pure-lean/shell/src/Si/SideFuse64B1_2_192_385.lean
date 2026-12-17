import PrismRunAppend
import SideFuse64B1_2_192_288
import SideFuse64B1_2_288_385
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_385 := cols_2_192_288 ++ cols_2_288_385
def mass_2_192_385 := summed mass_2_192_288 mass_2_288_385
theorem proved_2_192_385 : Run g2 (trace g2 (zeros base)) base cols_2_192_385 mass_2_192_385 :=
  Run.append proved_2_192_288 proved_2_288_385
#print axioms proved_2_192_385
end
end Thomson.Prism.Route.B1.Side64
