import PrismRunAppend
import SideCol42B3_0_327_350
import SideCol42B3_0_350_374
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_327_374 := cols_0_327_350 ++ cols_0_350_374
def mass_0_327_374 := summed mass_0_327_350 mass_0_350_374
theorem proved_0_327_374 : Run g0 (trace g0 (zeros base)) base cols_0_327_374 mass_0_327_374 :=
  Run.append proved_0_327_350 proved_0_350_374
#print axioms proved_0_327_374
end
end Thomson.Prism.Route.B3.Side42
