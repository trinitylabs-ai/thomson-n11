import PrismRunAppend
import SideCol60B3_2_233_256
import SideCol60B3_2_256_280
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_233_280 := cols_2_233_256 ++ cols_2_256_280
def mass_2_233_280 := summed mass_2_233_256 mass_2_256_280
theorem proved_2_233_280 : Run g2 (trace g2 (zeros base)) base cols_2_233_280 mass_2_233_280 :=
  Run.append proved_2_233_256 proved_2_256_280
#print axioms proved_2_233_280
end
end Thomson.Prism.Route.B3.Side60
