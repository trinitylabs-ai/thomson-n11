import PrismRunAppend
import SideCol42B0_2_147_172
import SideCol42B0_2_172_197
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_147_197 := cols_2_147_172 ++ cols_2_172_197
def mass_2_147_197 := summed mass_2_147_172 mass_2_172_197
theorem proved_2_147_197 : Run g2 (trace g2 (zeros base)) base cols_2_147_197 mass_2_147_197 :=
  Run.append proved_2_147_172 proved_2_172_197
#print axioms proved_2_147_197
end
end Thomson.Prism.Route.B0.Side42
