import SideFuse67B0_0_0_395
import SideFuse67B1_0_0_385
import SideFuse67B2_0_0_385
import SideFuse67B3_0_0_374
import SideFuse67B4_0_0_60
import SideFuse67B5_0_0_50
import SideFuse67B6_0_0_50
import SideFuse67B7_0_0_49
import SideCombine67P0_0_0_209
import SideCombine67P0_1_0_209
import SideCombine67P0_2_0_209
import SideCombine67P0_3_0_209
import SideCombine67BP0_0_0_209
import SideCombine67BP0_1_0_209
import SideCombine67BP0_2_0_209
import SideCombine67BP0_3_0_209
import PrismLedger0_0_55
import SideCashInt67
namespace Thomson.Prism.Route.Cash67
open Fold.U Spin42.After67
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked0 : check67 0 balance0 (close4 B0.Side67.mass_0_0_395 B1.Side67.mass_0_0_385 B2.Side67.mass_0_0_385 B3.Side67.mass_0_0_374) (close4 B4.Side67.mass_0_0_60 B5.Side67.mass_0_0_50 B6.Side67.mass_0_0_50 B7.Side67.mass_0_0_49) Spin42.After67.pay0_0_0_209 Spin42.After67.pay0_1_0_209 Spin42.After67.pay0_2_0_209 Spin42.After67.pay0_3_0_209 Spin42.After67B.pay0_0_0_209 Spin42.After67B.pay0_1_0_209 Spin42.After67B.pay0_2_0_209 Spin42.After67B.pay0_3_0_209 = true := by decide +kernel
#print axioms checked0
end
end Thomson.Prism.Route.Cash67
