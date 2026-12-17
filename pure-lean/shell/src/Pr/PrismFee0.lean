import PrismPort0_0
import PrismPort1_0
import PrismPort2_0
import PrismPort3_0
import PrismPort4_0
import PrismPort5_0
import PrismPort6_0
import PrismPort7_0
import PrismLedger0_0_55
import PrismTicket
namespace Thomson.Prism.Route
open Fold.U
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
theorem check0 : columnFee 0 balance0 B0.mass_0_0_395 B1.mass_0_0_385 B2.mass_0_0_385 B3.mass_0_0_374 B4.mass_0_0_60 B5.mass_0_0_50 B6.mass_0_0_50 B7.mass_0_0_49 = true := by decide +kernel
#print axioms check0
end
end Thomson.Prism.Route
