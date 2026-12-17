import PrismRunAppend
import SideCol48B1_1_336_360
import SideCol48B1_1_360_385
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_336_385 := cols_1_336_360 ++ cols_1_360_385
def mass_1_336_385 := summed mass_1_336_360 mass_1_360_385
theorem proved_1_336_385 : Run g1 (trace g1 (zeros base)) base cols_1_336_385 mass_1_336_385 :=
  Run.append proved_1_336_360 proved_1_360_385
#print axioms proved_1_336_385
end
end Thomson.Prism.Route.B1.Side48
