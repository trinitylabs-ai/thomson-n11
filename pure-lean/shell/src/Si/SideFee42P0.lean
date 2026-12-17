import SideFuse42B0_0_0_395
import SideFuse42B1_0_0_385
import SideFuse42B2_0_0_385
import SideFuse42B3_0_0_374
import SideFuse42B4_0_0_60
import SideFuse42B5_0_0_50
import SideFuse42B6_0_0_50
import SideFuse42B7_0_0_49
import SideCombine42P0_0_0_209
import SideCombine42P0_1_0_209
import SideCombine42P0_2_0_209
import SideCombine42P0_3_0_209
import PrismLedger0_0_55
import SideCashInt42
namespace Thomson.Prism.Route.Cash42
open Fold.U Spin42
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked0 : check42 0 balance0 (close4 B0.Side42.mass_0_0_395 B1.Side42.mass_0_0_385 B2.Side42.mass_0_0_385 B3.Side42.mass_0_0_374) (close4 B4.Side42.mass_0_0_60 B5.Side42.mass_0_0_50 B6.Side42.mass_0_0_50 B7.Side42.mass_0_0_49) pay0_0_0_209 pay0_1_0_209 pay0_2_0_209 pay0_3_0_209 = true := by decide +kernel
#print axioms checked0
end
end Thomson.Prism.Route.Cash42
