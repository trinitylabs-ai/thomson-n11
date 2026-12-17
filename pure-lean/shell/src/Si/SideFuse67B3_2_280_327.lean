import PrismRunAppend
import SideCol67B3_2_280_303
import SideCol67B3_2_303_327
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_280_327 := cols_2_280_303 ++ cols_2_303_327
def mass_2_280_327 := summed mass_2_280_303 mass_2_303_327
theorem proved_2_280_327 : Run g2 (trace g2 (zeros base)) base cols_2_280_327 mass_2_280_327 :=
  Run.append proved_2_280_303 proved_2_303_327
#print axioms proved_2_280_327
end
end Thomson.Prism.Route.B3.Side67
