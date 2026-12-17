import EarlyJetJointAll
import EarlyJetJointLift
namespace Thomson.EarlyJet.Kro.Joint.Bank
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem cubic15 : ok3 matrix 15 := by decide +kernel
theorem quartic15 : ∀ z, check4 matrix 15 z = true := by decide +kernel
theorem cubic16 : ok3 matrix 16 := by decide +kernel
theorem quartic16 : ∀ z, check4 matrix 16 z = true := by decide +kernel
theorem cubic17 : ok3 matrix 17 := by decide +kernel
theorem quartic17 : ∀ z, check4 matrix 17 z = true := by decide +kernel
theorem cubic18 : ok3 matrix 18 := by decide +kernel
theorem quartic18 : ∀ z, check4 matrix 18 z = true := by decide +kernel
end Thomson.EarlyJet.Kro.Joint.Bank
