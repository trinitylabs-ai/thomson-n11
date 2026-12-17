import PrismRunAppend
import SideCol42B0_1_197_221
import SideCol42B0_1_221_246
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_197_246 := cols_1_197_221 ++ cols_1_221_246
def mass_1_197_246 := summed mass_1_197_221 mass_1_221_246
theorem proved_1_197_246 : Run g1 (trace g1 (zeros base)) base cols_1_197_246 mass_1_197_246 :=
  Run.append proved_1_197_221 proved_1_221_246
#print axioms proved_1_197_246
end
end Thomson.Prism.Route.B0.Side42
