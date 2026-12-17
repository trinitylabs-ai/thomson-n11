import PrismRunAppend
import PrismThin4_1_0_32
import PrismThin4_1_32_28
namespace Thomson.Prism.Route.B4
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_1_0_60 := xs_1_0_32 ++ xs_1_32_28
def mass_1_0_60 := summed target_1_0_32 target_1_32_28
theorem proved_1_0_60 : Run g1 (trace g1 (zeros base)) base cols_1_0_60 mass_1_0_60 :=
  Run.append proof_1_0_32 proof_1_32_28
#print axioms proved_1_0_60
end
end Thomson.Prism.Route.B4
