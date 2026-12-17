import PrismRunAppend
import SideCol60B2_2_48_72
import SideCol60B2_2_72_96
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_48_96 := cols_2_48_72 ++ cols_2_72_96
def mass_2_48_96 := summed mass_2_48_72 mass_2_72_96
theorem proved_2_48_96 : Run g2 (trace g2 (zeros base)) base cols_2_48_96 mass_2_48_96 :=
  Run.append proved_2_48_72 proved_2_72_96
#print axioms proved_2_48_96
end
end Thomson.Prism.Route.B2.Side60
