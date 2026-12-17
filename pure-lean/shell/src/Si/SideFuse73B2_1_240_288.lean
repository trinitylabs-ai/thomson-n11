import PrismRunAppend
import SideCol73B2_1_240_264
import SideCol73B2_1_264_288
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_288 := cols_1_240_264 ++ cols_1_264_288
def mass_1_240_288 := summed mass_1_240_264 mass_1_264_288
theorem proved_1_240_288 : Run g1 (trace g1 (zeros base)) base cols_1_240_288 mass_1_240_288 :=
  Run.append proved_1_240_264 proved_1_264_288
#print axioms proved_1_240_288
end
end Thomson.Prism.Route.B2.Side73
