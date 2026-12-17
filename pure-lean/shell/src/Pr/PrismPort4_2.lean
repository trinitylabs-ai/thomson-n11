import PrismRunAppend
import PrismThin4_2_0_32
import PrismThin4_2_32_28
namespace Thomson.Prism.Route.B4
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_2_0_60 := xs_2_0_32 ++ xs_2_32_28
def mass_2_0_60 := summed target_2_0_32 target_2_32_28
theorem proved_2_0_60 : Run g2 (trace g2 (zeros base)) base cols_2_0_60 mass_2_0_60 :=
  Run.append proof_2_0_32 proof_2_32_28
#print axioms proved_2_0_60
end
end Thomson.Prism.Route.B4
