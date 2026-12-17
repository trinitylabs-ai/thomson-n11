import PrismRunAppend
import SideCol64B3_2_46_69
import SideCol64B3_2_69_93
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_46_93 := cols_2_46_69 ++ cols_2_69_93
def mass_2_46_93 := summed mass_2_46_69 mass_2_69_93
theorem proved_2_46_93 : Run g2 (trace g2 (zeros base)) base cols_2_46_93 mass_2_46_93 :=
  Run.append proved_2_46_69 proved_2_69_93
#print axioms proved_2_46_93
end
end Thomson.Prism.Route.B3.Side64
