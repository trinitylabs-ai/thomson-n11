import SideFuse60B0_2_0_395
import SideFuse60B1_2_0_385
import SideFuse60B2_2_0_385
import SideFuse60B3_2_0_374
import SideFuse60B4_2_0_60
import SideFuse60B5_2_0_50
import SideFuse60B6_2_0_50
import SideFuse60B7_2_0_49
import SideCombine60P2_0_0_209
import SideCombine60P2_1_0_209
import SideCombine60P2_2_0_209
import SideCombine60P2_3_0_209
import PrismLedger2_0_55
import SideCashInt60
namespace Thomson.Prism.Route.Cash60
open Fold.U Spin42.After60
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked2 : check60 2 balance2 (close4 B0.Side60.mass_2_0_395 B1.Side60.mass_2_0_385 B2.Side60.mass_2_0_385 B3.Side60.mass_2_0_374) (close4 B4.Side60.mass_2_0_60 B5.Side60.mass_2_0_50 B6.Side60.mass_2_0_50 B7.Side60.mass_2_0_49) pay2_0_0_209 pay2_1_0_209 pay2_2_0_209 pay2_3_0_209 = true := by decide +kernel
#print axioms checked2
end
end Thomson.Prism.Route.Cash60
