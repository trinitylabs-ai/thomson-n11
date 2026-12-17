import PrismRunAppend
import SideCol64B0_1_345_370
import SideCol64B0_1_370_395
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_345_395 := cols_1_345_370 ++ cols_1_370_395
def mass_1_345_395 := summed mass_1_345_370 mass_1_370_395
theorem proved_1_345_395 : Run g1 (trace g1 (zeros base)) base cols_1_345_395 mass_1_345_395 :=
  Run.append proved_1_345_370 proved_1_370_395
#print axioms proved_1_345_395
end
end Thomson.Prism.Route.B0.Side64
