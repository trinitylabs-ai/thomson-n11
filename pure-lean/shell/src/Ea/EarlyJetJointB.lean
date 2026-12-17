import EarlyJetJointAll
import EarlyJetJointLift
namespace Thomson.EarlyJet.Kro.Joint.Bank
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem cubic5 : ok3 matrix 5 := by decide +kernel
theorem quartic5 : ∀ z, check4 matrix 5 z = true := by decide +kernel
theorem cubic6 : ok3 matrix 6 := by decide +kernel
theorem quartic6 : ∀ z, check4 matrix 6 z = true := by decide +kernel
theorem cubic7 : ok3 matrix 7 := by decide +kernel
theorem quartic7 : ∀ z, check4 matrix 7 z = true := by decide +kernel
theorem cubic8 : ok3 matrix 8 := by decide +kernel
theorem quartic8 : ∀ z, check4 matrix 8 z = true := by decide +kernel
theorem cubic9 : ok3 matrix 9 := by decide +kernel
theorem quartic9 : ∀ z, check4 matrix 9 z = true := by decide +kernel
end Thomson.EarlyJet.Kro.Joint.Bank
