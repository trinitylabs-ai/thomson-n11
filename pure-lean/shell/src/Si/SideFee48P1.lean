import SideFuse48B0_1_0_395
import SideFuse48B1_1_0_385
import SideFuse48B2_1_0_385
import SideFuse48B3_1_0_374
import SideFuse48B4_1_0_60
import SideFuse48B5_1_0_50
import SideFuse48B6_1_0_50
import SideFuse48B7_1_0_49
import SideCombine48P1_0_0_209
import SideCombine48P1_1_0_209
import SideCombine48P1_2_0_209
import SideCombine48P1_3_0_209
import PrismLedger1_0_55
import SideCashInt48
namespace Thomson.Prism.Route.Cash48
open Fold.U Spin42.Late
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked1 : check48 1 balance1 (close4 B0.Side48.mass_1_0_395 B1.Side48.mass_1_0_385 B2.Side48.mass_1_0_385 B3.Side48.mass_1_0_374) (close4 B4.Side48.mass_1_0_60 B5.Side48.mass_1_0_50 B6.Side48.mass_1_0_50 B7.Side48.mass_1_0_49) pay1_0_0_209 pay1_1_0_209 pay1_2_0_209 pay1_3_0_209 = true := by decide +kernel
#print axioms checked1
end
end Thomson.Prism.Route.Cash48
