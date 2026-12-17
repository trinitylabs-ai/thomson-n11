import PrismRunAppend
import SideCol69B0_2_197_221
import SideCol69B0_2_221_246
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_197_246 := cols_2_197_221 ++ cols_2_221_246
def mass_2_197_246 := summed mass_2_197_221 mass_2_221_246
theorem proved_2_197_246 : Run g2 (trace g2 (zeros base)) base cols_2_197_246 mass_2_197_246 :=
  Run.append proved_2_197_221 proved_2_221_246
#print axioms proved_2_197_246
end
end Thomson.Prism.Route.B0.Side69
