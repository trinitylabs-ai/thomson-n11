import EarlyJetJointAll
import EarlyJetJointLift
namespace Thomson.EarlyJet.Kro.Joint.Bank
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem cubic10 : ok3 matrix 10 := by decide +kernel
theorem quartic10 : ∀ z, check4 matrix 10 z = true := by decide +kernel
theorem cubic11 : ok3 matrix 11 := by decide +kernel
theorem quartic11 : ∀ z, check4 matrix 11 z = true := by decide +kernel
theorem cubic12 : ok3 matrix 12 := by decide +kernel
theorem quartic12 : ∀ z, check4 matrix 12 z = true := by decide +kernel
theorem cubic13 : ok3 matrix 13 := by decide +kernel
theorem quartic13 : ∀ z, check4 matrix 13 z = true := by decide +kernel
theorem cubic14 : ok3 matrix 14 := by decide +kernel
theorem quartic14 : ∀ z, check4 matrix 14 z = true := by decide +kernel
end Thomson.EarlyJet.Kro.Joint.Bank
