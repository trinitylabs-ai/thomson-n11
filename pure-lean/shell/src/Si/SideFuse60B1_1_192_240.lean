import PrismRunAppend
import SideCol60B1_1_192_216
import SideCol60B1_1_216_240
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_240 := cols_1_192_216 ++ cols_1_216_240
def mass_1_192_240 := summed mass_1_192_216 mass_1_216_240
theorem proved_1_192_240 : Run g1 (trace g1 (zeros base)) base cols_1_192_240 mass_1_192_240 :=
  Run.append proved_1_192_216 proved_1_216_240
#print axioms proved_1_192_240
end
end Thomson.Prism.Route.B1.Side60
