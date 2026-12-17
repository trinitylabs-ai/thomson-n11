import PrismRunAppend
import SideCol60B3_1_327_350
import SideCol60B3_1_350_374
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_327_374 := cols_1_327_350 ++ cols_1_350_374
def mass_1_327_374 := summed mass_1_327_350 mass_1_350_374
theorem proved_1_327_374 : Run g1 (trace g1 (zeros base)) base cols_1_327_374 mass_1_327_374 :=
  Run.append proved_1_327_350 proved_1_350_374
#print axioms proved_1_327_374
end
end Thomson.Prism.Route.B3.Side60
