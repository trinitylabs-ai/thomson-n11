import EarlyJetJointAll
import EarlyJetJointLift
namespace Thomson.EarlyJet.Kro.Joint.Bank
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem level2 : ok2 matrix := by decide +kernel
theorem cubic0 : ok3 matrix 0 := by decide +kernel
theorem quartic0 : ∀ z, check4 matrix 0 z = true := by decide +kernel
theorem cubic1 : ok3 matrix 1 := by decide +kernel
theorem quartic1 : ∀ z, check4 matrix 1 z = true := by decide +kernel
theorem cubic2 : ok3 matrix 2 := by decide +kernel
theorem quartic2 : ∀ z, check4 matrix 2 z = true := by decide +kernel
theorem cubic3 : ok3 matrix 3 := by decide +kernel
theorem quartic3 : ∀ z, check4 matrix 3 z = true := by decide +kernel
theorem cubic4 : ok3 matrix 4 := by decide +kernel
theorem quartic4 : ∀ z, check4 matrix 4 z = true := by decide +kernel
end Thomson.EarlyJet.Kro.Joint.Bank
