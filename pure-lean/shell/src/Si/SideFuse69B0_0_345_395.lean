import PrismRunAppend
import SideCol69B0_0_345_370
import SideCol69B0_0_370_395
namespace Thomson.Prism.Route.B0.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_345_395 := cols_0_345_370 ++ cols_0_370_395
def mass_0_345_395 := summed mass_0_345_370 mass_0_370_395
theorem proved_0_345_395 : Run g0 (trace g0 (zeros base)) base cols_0_345_395 mass_0_345_395 :=
  Run.append proved_0_345_370 proved_0_370_395
#print axioms proved_0_345_395
end
end Thomson.Prism.Route.B0.Side69
