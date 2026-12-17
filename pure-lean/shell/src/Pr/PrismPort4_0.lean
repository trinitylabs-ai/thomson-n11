import PrismRunAppend
import PrismThin4_0_0_32
import PrismThin4_0_32_28
namespace Thomson.Prism.Route.B4
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_0_0_60 := xs_0_0_32 ++ xs_0_32_28
def mass_0_0_60 := summed target_0_0_32 target_0_32_28
theorem proved_0_0_60 : Run g0 (trace g0 (zeros base)) base cols_0_0_60 mass_0_0_60 :=
  Run.append proof_0_0_32 proof_0_32_28
#print axioms proved_0_0_60
end
end Thomson.Prism.Route.B4
