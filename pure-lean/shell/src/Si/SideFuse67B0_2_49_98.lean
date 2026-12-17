import PrismRunAppend
import SideCol67B0_2_49_73
import SideCol67B0_2_73_98
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_49_98 := cols_2_49_73 ++ cols_2_73_98
def mass_2_49_98 := summed mass_2_49_73 mass_2_73_98
theorem proved_2_49_98 : Run g2 (trace g2 (zeros base)) base cols_2_49_98 mass_2_49_98 :=
  Run.append proved_2_49_73 proved_2_73_98
#print axioms proved_2_49_98
end
end Thomson.Prism.Route.B0.Side67
