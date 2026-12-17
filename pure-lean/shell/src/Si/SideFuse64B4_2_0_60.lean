import PrismRunAppend
import SideCol64B4_2_0_30
import SideCol64B4_2_30_60
namespace Thomson.Prism.Route.B4.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_60 := cols_2_0_30 ++ cols_2_30_60
def mass_2_0_60 := summed mass_2_0_30 mass_2_30_60
theorem proved_2_0_60 : Run g2 (trace g2 (zeros base)) base cols_2_0_60 mass_2_0_60 :=
  Run.append proved_2_0_30 proved_2_30_60
#print axioms proved_2_0_60
end
end Thomson.Prism.Route.B4.Side64
