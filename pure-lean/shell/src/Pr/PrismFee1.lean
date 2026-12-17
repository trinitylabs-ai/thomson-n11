import PrismPort0_1
import PrismPort1_1
import PrismPort2_1
import PrismPort3_1
import PrismPort4_1
import PrismPort5_1
import PrismPort6_1
import PrismPort7_1
import PrismLedger1_0_55
import PrismTicket
namespace Thomson.Prism.Route
open Fold.U
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
theorem check1 : columnFee 1 balance1 B0.mass_1_0_395 B1.mass_1_0_385 B2.mass_1_0_385 B3.mass_1_0_374 B4.mass_1_0_60 B5.mass_1_0_50 B6.mass_1_0_50 B7.mass_1_0_49 = true := by decide +kernel
#print axioms check1
end
end Thomson.Prism.Route
