import PrismRunAppend
import SideCol42B3_1_233_256
import SideCol42B3_1_256_280
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_233_280 := cols_1_233_256 ++ cols_1_256_280
def mass_1_233_280 := summed mass_1_233_256 mass_1_256_280
theorem proved_1_233_280 : Run g1 (trace g1 (zeros base)) base cols_1_233_280 mass_1_233_280 :=
  Run.append proved_1_233_256 proved_1_256_280
#print axioms proved_1_233_280
end
end Thomson.Prism.Route.B3.Side42
