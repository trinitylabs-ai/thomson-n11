import PrismRunAppend
import PrismThin7_2_0_32
import PrismThin7_2_32_17
namespace Thomson.Prism.Route.B7
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_2_0_49 := xs_2_0_32 ++ xs_2_32_17
def mass_2_0_49 := summed target_2_0_32 target_2_32_17
theorem proved_2_0_49 : Run g2 (trace g2 (zeros base)) base cols_2_0_49 mass_2_0_49 :=
  Run.append proof_2_0_32 proof_2_32_17
#print axioms proved_2_0_49
end
end Thomson.Prism.Route.B7
