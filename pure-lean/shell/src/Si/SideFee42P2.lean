import SideFuse42B0_2_0_395
import SideFuse42B1_2_0_385
import SideFuse42B2_2_0_385
import SideFuse42B3_2_0_374
import SideFuse42B4_2_0_60
import SideFuse42B5_2_0_50
import SideFuse42B6_2_0_50
import SideFuse42B7_2_0_49
import SideCombine42P2_0_0_209
import SideCombine42P2_1_0_209
import SideCombine42P2_2_0_209
import SideCombine42P2_3_0_209
import PrismLedger2_0_55
import SideCashInt42
namespace Thomson.Prism.Route.Cash42
open Fold.U Spin42
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked2 : check42 2 balance2 (close4 B0.Side42.mass_2_0_395 B1.Side42.mass_2_0_385 B2.Side42.mass_2_0_385 B3.Side42.mass_2_0_374) (close4 B4.Side42.mass_2_0_60 B5.Side42.mass_2_0_50 B6.Side42.mass_2_0_50 B7.Side42.mass_2_0_49) pay2_0_0_209 pay2_1_0_209 pay2_2_0_209 pay2_3_0_209 = true := by decide +kernel
#print axioms checked2
end
end Thomson.Prism.Route.Cash42
