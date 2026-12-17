import PrismRunAppend
import SideFuse64B2_0_192_240
import SideFuse64B2_0_240_288
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_192_288 := cols_0_192_240 ++ cols_0_240_288
def mass_0_192_288 := summed mass_0_192_240 mass_0_240_288
theorem proved_0_192_288 : Run g0 (trace g0 (zeros base)) base cols_0_192_288 mass_0_192_288 :=
  Run.append proved_0_192_240 proved_0_240_288
#print axioms proved_0_192_288
end
end Thomson.Prism.Route.B2.Side64
