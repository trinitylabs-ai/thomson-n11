import PrismRunAppend
import SideCol60B2_2_240_264
import SideCol60B2_2_264_288
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_240_288 := cols_2_240_264 ++ cols_2_264_288
def mass_2_240_288 := summed mass_2_240_264 mass_2_264_288
theorem proved_2_240_288 : Run g2 (trace g2 (zeros base)) base cols_2_240_288 mass_2_240_288 :=
  Run.append proved_2_240_264 proved_2_264_288
#print axioms proved_2_240_288
end
end Thomson.Prism.Route.B2.Side60
