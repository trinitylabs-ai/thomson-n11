import PrismRunAppend
import SideCol42B1_2_336_360
import SideCol42B1_2_360_385
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_336_385 := cols_2_336_360 ++ cols_2_360_385
def mass_2_336_385 := summed mass_2_336_360 mass_2_360_385
theorem proved_2_336_385 : Run g2 (trace g2 (zeros base)) base cols_2_336_385 mass_2_336_385 :=
  Run.append proved_2_336_360 proved_2_360_385
#print axioms proved_2_336_385
end
end Thomson.Prism.Route.B1.Side42
