import SideFuse67B0_1_0_395
import SideFuse67B1_1_0_385
import SideFuse67B2_1_0_385
import SideFuse67B3_1_0_374
import SideFuse67B4_1_0_60
import SideFuse67B5_1_0_50
import SideFuse67B6_1_0_50
import SideFuse67B7_1_0_49
import SideCombine67P1_0_0_209
import SideCombine67P1_1_0_209
import SideCombine67P1_2_0_209
import SideCombine67P1_3_0_209
import SideCombine67BP1_0_0_209
import SideCombine67BP1_1_0_209
import SideCombine67BP1_2_0_209
import SideCombine67BP1_3_0_209
import PrismLedger1_0_55
import SideCashInt67
namespace Thomson.Prism.Route.Cash67
open Fold.U Spin42.After67
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
theorem checked1 : check67 1 balance1 (close4 B0.Side67.mass_1_0_395 B1.Side67.mass_1_0_385 B2.Side67.mass_1_0_385 B3.Side67.mass_1_0_374) (close4 B4.Side67.mass_1_0_60 B5.Side67.mass_1_0_50 B6.Side67.mass_1_0_50 B7.Side67.mass_1_0_49) Spin42.After67.pay1_0_0_209 Spin42.After67.pay1_1_0_209 Spin42.After67.pay1_2_0_209 Spin42.After67.pay1_3_0_209 Spin42.After67B.pay1_0_0_209 Spin42.After67B.pay1_1_0_209 Spin42.After67B.pay1_2_0_209 Spin42.After67B.pay1_3_0_209 = true := by decide +kernel
#print axioms checked1
end
end Thomson.Prism.Route.Cash67
