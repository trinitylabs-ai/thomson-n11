import PrismRunAppend
import PrismThin5_0_0_32
import PrismThin5_0_32_18
namespace Thomson.Prism.Route.B5
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_0_0_50 := xs_0_0_32 ++ xs_0_32_18
def mass_0_0_50 := summed target_0_0_32 target_0_32_18
theorem proved_0_0_50 : Run g0 (trace g0 (zeros base)) base cols_0_0_50 mass_0_0_50 :=
  Run.append proof_0_0_32 proof_0_32_18
#print axioms proved_0_0_50
end
end Thomson.Prism.Route.B5
