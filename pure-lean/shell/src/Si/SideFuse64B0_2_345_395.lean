import PrismRunAppend
import SideCol64B0_2_345_370
import SideCol64B0_2_370_395
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_345_395 := cols_2_345_370 ++ cols_2_370_395
def mass_2_345_395 := summed mass_2_345_370 mass_2_370_395
theorem proved_2_345_395 : Run g2 (trace g2 (zeros base)) base cols_2_345_395 mass_2_345_395 :=
  Run.append proved_2_345_370 proved_2_370_395
#print axioms proved_2_345_395
end
end Thomson.Prism.Route.B0.Side64
