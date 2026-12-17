import PrismPort0_2
import PrismPort1_2
import PrismPort2_2
import PrismPort3_2
import PrismPort4_2
import PrismPort5_2
import PrismPort6_2
import PrismPort7_2
import PrismLedger2_0_55
import PrismTicket
namespace Thomson.Prism.Route
open Fold.U
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
theorem check2 : columnFee 2 balance2 B0.mass_2_0_395 B1.mass_2_0_385 B2.mass_2_0_385 B3.mass_2_0_374 B4.mass_2_0_60 B5.mass_2_0_50 B6.mass_2_0_50 B7.mass_2_0_49 = true := by decide +kernel
#print axioms check2
end
end Thomson.Prism.Route
