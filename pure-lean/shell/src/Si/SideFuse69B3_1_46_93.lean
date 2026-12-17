import PrismRunAppend
import SideCol69B3_1_46_69
import SideCol69B3_1_69_93
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_46_93 := cols_1_46_69 ++ cols_1_69_93
def mass_1_46_93 := summed mass_1_46_69 mass_1_69_93
theorem proved_1_46_93 : Run g1 (trace g1 (zeros base)) base cols_1_46_93 mass_1_46_93 :=
  Run.append proved_1_46_69 proved_1_69_93
#print axioms proved_1_46_93
end
end Thomson.Prism.Route.B3.Side69
