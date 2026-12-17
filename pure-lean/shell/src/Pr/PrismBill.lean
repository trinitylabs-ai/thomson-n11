import PrismBudgetInt
import EarlyJetPrice74Data
namespace Thomson.Prism.Route
open Thomson.EarlyJet.Price74
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
theorem charge_limit : bigBill all ≤ 2^374 := by decide +kernel
theorem joint_limit : sizeTest (2^374) (2^165) = true := by decide +kernel
#print axioms charge_limit
#print axioms joint_limit
end Thomson.Prism.Route
