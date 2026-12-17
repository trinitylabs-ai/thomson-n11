import PrismRunAppend
import SideCol69B0_0_197_221
import SideCol69B0_0_221_246
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_197_246 := cols_0_197_221 ++ cols_0_221_246
def mass_0_197_246 := summed mass_0_197_221 mass_0_221_246
theorem proved_0_197_246 : Run g0 (trace g0 (zeros base)) base cols_0_197_246 mass_0_197_246 :=
  Run.append proved_0_197_221 proved_0_221_246
#print axioms proved_0_197_246
end
end Thomson.Prism.Route.B0.Side69
