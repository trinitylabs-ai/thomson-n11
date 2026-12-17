import PrismRunAppend
import PrismThin7_0_0_32
import PrismThin7_0_32_17
namespace Thomson.Prism.Route.B7
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_0_0_49 := xs_0_0_32 ++ xs_0_32_17
def mass_0_0_49 := summed target_0_0_32 target_0_32_17
theorem proved_0_0_49 : Run g0 (trace g0 (zeros base)) base cols_0_0_49 mass_0_0_49 :=
  Run.append proof_0_0_32 proof_0_32_17
#print axioms proved_0_0_49
end
end Thomson.Prism.Route.B7
