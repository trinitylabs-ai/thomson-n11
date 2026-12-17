import PrismRunAppend
import SideCol60B2_0_240_264
import SideCol60B2_0_264_288
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_240_288 := cols_0_240_264 ++ cols_0_264_288
def mass_0_240_288 := summed mass_0_240_264 mass_0_264_288
theorem proved_0_240_288 : Run g0 (trace g0 (zeros base)) base cols_0_240_288 mass_0_240_288 :=
  Run.append proved_0_240_264 proved_0_264_288
#print axioms proved_0_240_288
end
end Thomson.Prism.Route.B2.Side60
