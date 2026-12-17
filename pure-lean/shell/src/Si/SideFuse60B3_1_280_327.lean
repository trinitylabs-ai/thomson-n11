import PrismRunAppend
import SideCol60B3_1_280_303
import SideCol60B3_1_303_327
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_280_327 := cols_1_280_303 ++ cols_1_303_327
def mass_1_280_327 := summed mass_1_280_303 mass_1_303_327
theorem proved_1_280_327 : Run g1 (trace g1 (zeros base)) base cols_1_280_327 mass_1_280_327 :=
  Run.append proved_1_280_303 proved_1_303_327
#print axioms proved_1_280_327
end
end Thomson.Prism.Route.B3.Side60
