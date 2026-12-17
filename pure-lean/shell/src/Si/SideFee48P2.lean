import SideFuse48B0_2_0_395
import SideFuse48B1_2_0_385
import SideFuse48B2_2_0_385
import SideFuse48B3_2_0_374
import SideFuse48B4_2_0_60
import SideFuse48B5_2_0_50
import SideFuse48B6_2_0_50
import SideFuse48B7_2_0_49
import SideCombine48P2_0_0_209
import SideCombine48P2_1_0_209
import SideCombine48P2_2_0_209
import SideCombine48P2_3_0_209
import PrismLedger2_0_55
import SideCashInt48
namespace Thomson.Prism.Route.Cash48
open Fold.U Spin42.Late
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked2 : check48 2 balance2 (close4 B0.Side48.mass_2_0_395 B1.Side48.mass_2_0_385 B2.Side48.mass_2_0_385 B3.Side48.mass_2_0_374) (close4 B4.Side48.mass_2_0_60 B5.Side48.mass_2_0_50 B6.Side48.mass_2_0_50 B7.Side48.mass_2_0_49) pay2_0_0_209 pay2_1_0_209 pay2_2_0_209 pay2_3_0_209 = true := by decide +kernel
#print axioms checked2
end
end Thomson.Prism.Route.Cash48
