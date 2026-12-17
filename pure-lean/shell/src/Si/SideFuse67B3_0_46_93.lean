import PrismRunAppend
import SideCol67B3_0_46_69
import SideCol67B3_0_69_93
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_46_93 := cols_0_46_69 ++ cols_0_69_93
def mass_0_46_93 := summed mass_0_46_69 mass_0_69_93
theorem proved_0_46_93 : Run g0 (trace g0 (zeros base)) base cols_0_46_93 mass_0_46_93 :=
  Run.append proved_0_46_69 proved_0_69_93
#print axioms proved_0_46_93
end
end Thomson.Prism.Route.B3.Side67
