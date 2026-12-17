import PrismRunAppend
import SideCol60B3_0_280_303
import SideCol60B3_0_303_327
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_280_327 := cols_0_280_303 ++ cols_0_303_327
def mass_0_280_327 := summed mass_0_280_303 mass_0_303_327
theorem proved_0_280_327 : Run g0 (trace g0 (zeros base)) base cols_0_280_327 mass_0_280_327 :=
  Run.append proved_0_280_303 proved_0_303_327
#print axioms proved_0_280_327
end
end Thomson.Prism.Route.B3.Side60
