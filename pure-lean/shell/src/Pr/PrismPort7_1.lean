import PrismRunAppend
import PrismThin7_1_0_32
import PrismThin7_1_32_17
namespace Thomson.Prism.Route.B7
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_1_0_49 := xs_1_0_32 ++ xs_1_32_17
def mass_1_0_49 := summed target_1_0_32 target_1_32_17
theorem proved_1_0_49 : Run g1 (trace g1 (zeros base)) base cols_1_0_49 mass_1_0_49 :=
  Run.append proof_1_0_32 proof_1_32_17
#print axioms proved_1_0_49
end
end Thomson.Prism.Route.B7
