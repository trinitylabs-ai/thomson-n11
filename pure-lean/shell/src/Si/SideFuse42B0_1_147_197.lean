import PrismRunAppend
import SideCol42B0_1_147_172
import SideCol42B0_1_172_197
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_147_197 := cols_1_147_172 ++ cols_1_172_197
def mass_1_147_197 := summed mass_1_147_172 mass_1_172_197
theorem proved_1_147_197 : Run g1 (trace g1 (zeros base)) base cols_1_147_197 mass_1_147_197 :=
  Run.append proved_1_147_172 proved_1_172_197
#print axioms proved_1_147_197
end
end Thomson.Prism.Route.B0.Side42
