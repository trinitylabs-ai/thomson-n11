import PrismRunAppend
import SideCol69B1_2_192_216
import SideCol69B1_2_216_240
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_240 := cols_2_192_216 ++ cols_2_216_240
def mass_2_192_240 := summed mass_2_192_216 mass_2_216_240
theorem proved_2_192_240 : Run g2 (trace g2 (zeros base)) base cols_2_192_240 mass_2_192_240 :=
  Run.append proved_2_192_216 proved_2_216_240
#print axioms proved_2_192_240
end
end Thomson.Prism.Route.B1.Side69
