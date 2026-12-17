import PrismRunAppend
import SideCol64B1_0_336_360
import SideCol64B1_0_360_385
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_336_385 := cols_0_336_360 ++ cols_0_360_385
def mass_0_336_385 := summed mass_0_336_360 mass_0_360_385
theorem proved_0_336_385 : Run g0 (trace g0 (zeros base)) base cols_0_336_385 mass_0_336_385 :=
  Run.append proved_0_336_360 proved_0_360_385
#print axioms proved_0_336_385
end
end Thomson.Prism.Route.B1.Side64
