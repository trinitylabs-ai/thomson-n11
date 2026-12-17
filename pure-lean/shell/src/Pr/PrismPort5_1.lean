import PrismRunAppend
import PrismThin5_1_0_32
import PrismThin5_1_32_18
namespace Thomson.Prism.Route.B5
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_1_0_50 := xs_1_0_32 ++ xs_1_32_18
def mass_1_0_50 := summed target_1_0_32 target_1_32_18
theorem proved_1_0_50 : Run g1 (trace g1 (zeros base)) base cols_1_0_50 mass_1_0_50 :=
  Run.append proof_1_0_32 proof_1_32_18
#print axioms proved_1_0_50
end
end Thomson.Prism.Route.B5
