import PrismRunAppend
import SideCol42B3_0_233_256
import SideCol42B3_0_256_280
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_233_280 := cols_0_233_256 ++ cols_0_256_280
def mass_0_233_280 := summed mass_0_233_256 mass_0_256_280
theorem proved_0_233_280 : Run g0 (trace g0 (zeros base)) base cols_0_233_280 mass_0_233_280 :=
  Run.append proved_0_233_256 proved_0_256_280
#print axioms proved_0_233_280
end
end Thomson.Prism.Route.B3.Side42
