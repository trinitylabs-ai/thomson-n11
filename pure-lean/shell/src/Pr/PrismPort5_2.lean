import PrismRunAppend
import PrismThin5_2_0_32
import PrismThin5_2_32_18
namespace Thomson.Prism.Route.B5
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_2_0_50 := xs_2_0_32 ++ xs_2_32_18
def mass_2_0_50 := summed target_2_0_32 target_2_32_18
theorem proved_2_0_50 : Run g2 (trace g2 (zeros base)) base cols_2_0_50 mass_2_0_50 :=
  Run.append proof_2_0_32 proof_2_32_18
#print axioms proved_2_0_50
end
end Thomson.Prism.Route.B5
