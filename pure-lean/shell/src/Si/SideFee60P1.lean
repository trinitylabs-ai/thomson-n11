import SideFuse60B0_1_0_395
import SideFuse60B1_1_0_385
import SideFuse60B2_1_0_385
import SideFuse60B3_1_0_374
import SideFuse60B4_1_0_60
import SideFuse60B5_1_0_50
import SideFuse60B6_1_0_50
import SideFuse60B7_1_0_49
import SideCombine60P1_0_0_209
import SideCombine60P1_1_0_209
import SideCombine60P1_2_0_209
import SideCombine60P1_3_0_209
import PrismLedger1_0_55
import SideCashInt60
namespace Thomson.Prism.Route.Cash60
open Fold.U Spin42.After60
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked1 : check60 1 balance1 (close4 B0.Side60.mass_1_0_395 B1.Side60.mass_1_0_385 B2.Side60.mass_1_0_385 B3.Side60.mass_1_0_374) (close4 B4.Side60.mass_1_0_60 B5.Side60.mass_1_0_50 B6.Side60.mass_1_0_50 B7.Side60.mass_1_0_49) pay1_0_0_209 pay1_1_0_209 pay1_2_0_209 pay1_3_0_209 = true := by decide +kernel
#print axioms checked1
end
end Thomson.Prism.Route.Cash60
