import PrismRunAppend
import SideCol48B0_0_147_172
import SideCol48B0_0_172_197
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_147_197 := cols_0_147_172 ++ cols_0_172_197
def mass_0_147_197 := summed mass_0_147_172 mass_0_172_197
theorem proved_0_147_197 : Run g0 (trace g0 (zeros base)) base cols_0_147_197 mass_0_147_197 :=
  Run.append proved_0_147_172 proved_0_172_197
#print axioms proved_0_147_197
end
end Thomson.Prism.Route.B0.Side48
