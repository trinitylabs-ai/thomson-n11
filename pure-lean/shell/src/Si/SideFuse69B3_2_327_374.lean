import PrismRunAppend
import SideCol69B3_2_327_350
import SideCol69B3_2_350_374
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_327_374 := cols_2_327_350 ++ cols_2_350_374
def mass_2_327_374 := summed mass_2_327_350 mass_2_350_374
theorem proved_2_327_374 : Run g2 (trace g2 (zeros base)) base cols_2_327_374 mass_2_327_374 :=
  Run.append proved_2_327_350 proved_2_350_374
#print axioms proved_2_327_374
end
end Thomson.Prism.Route.B3.Side69
