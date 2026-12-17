import PrismRunAppend
import SideCol64B1_0_192_216
import SideCol64B1_0_216_240
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_192_240 := cols_0_192_216 ++ cols_0_216_240
def mass_0_192_240 := summed mass_0_192_216 mass_0_216_240
theorem proved_0_192_240 : Run g0 (trace g0 (zeros base)) base cols_0_192_240 mass_0_192_240 :=
  Run.append proved_0_192_216 proved_0_216_240
#print axioms proved_0_192_240
end
end Thomson.Prism.Route.B1.Side64
