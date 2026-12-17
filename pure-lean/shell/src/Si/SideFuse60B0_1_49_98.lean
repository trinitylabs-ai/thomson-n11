import PrismRunAppend
import SideCol60B0_1_49_73
import SideCol60B0_1_73_98
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_49_98 := cols_1_49_73 ++ cols_1_73_98
def mass_1_49_98 := summed mass_1_49_73 mass_1_73_98
theorem proved_1_49_98 : Run g1 (trace g1 (zeros base)) base cols_1_49_98 mass_1_49_98 :=
  Run.append proved_1_49_73 proved_1_73_98
#print axioms proved_1_49_98
end
end Thomson.Prism.Route.B0.Side60
