import EarlyJetJointA
import EarlyJetJointB
import EarlyJetJointC
import EarlyJetJointD
import EarlyJetJointAggregate
import EarlyJetJointScatter
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Packet Packed
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
theorem level3 : ∀ p, ok3 matrix p := by
  intro p
  fin_cases p
  · exact cubic0
  · exact cubic1
  · exact cubic2
  · exact cubic3
  · exact cubic4
  · exact cubic5
  · exact cubic6
  · exact cubic7
  · exact cubic8
  · exact cubic9
  · exact cubic10
  · exact cubic11
  · exact cubic12
  · exact cubic13
  · exact cubic14
  · exact cubic15
  · exact cubic16
  · exact cubic17
  · exact cubic18
theorem level4 : ∀ p q, check4 matrix p q = true := by
  intro p
  fin_cases p
  · exact quartic0
  · exact quartic1
  · exact quartic2
  · exact quartic3
  · exact quartic4
  · exact quartic5
  · exact quartic6
  · exact quartic7
  · exact quartic8
  · exact quartic9
  · exact quartic10
  · exact quartic11
  · exact quartic12
  · exact quartic13
  · exact quartic14
  · exact quartic15
  · exact quartic16
  · exact quartic17
  · exact quartic18
theorem complete : Complete blocks 0 matrix := by
  unfold matrix
  refine Complete.append (i:=0) (of_quick fast0) ?_
  refine Complete.append (i:=19) (of_quick fast1) ?_
  refine Complete.append (i:=38) (of_quick fast2) ?_
  refine Complete.append (i:=57) (of_quick fast3) ?_
  refine Complete.append (i:=76) (of_quick fast4) ?_
  refine Complete.append (i:=95) (of_quick fast5) ?_
  refine Complete.append (i:=114) (of_quick fast6) ?_
  refine Complete.append (i:=133) (of_quick fast7) ?_
  refine Complete.append (i:=152) (of_quick fast8) ?_
  refine Complete.append (i:=171) (of_quick fast9) ?_
  refine Complete.append (i:=190) (of_quick fast10) ?_
  refine Complete.append (i:=209) (of_quick fast11) ?_
  refine Complete.append (i:=228) (of_quick fast12) ?_
  refine Complete.append (i:=247) (of_quick fast13) ?_
  refine Complete.append (i:=266) (of_quick fast14) ?_
  refine Complete.append (i:=285) (of_quick fast15) ?_
  refine Complete.append (i:=304) (of_quick fast16) ?_
  refine Complete.append (i:=323) (of_quick fast17) ?_
  refine Complete.append (i:=342) (of_quick fast18) ?_
  refine Complete.append (i:=361) (of_quick fast19) ?_
  exact Complete.nil
end Thomson.EarlyJet.Kro.Joint.Bank
#print axioms Thomson.EarlyJet.Kro.Joint.Bank.complete
#print axioms Thomson.EarlyJet.Kro.Joint.Bank.level2
#print axioms Thomson.EarlyJet.Kro.Joint.Bank.level3
#print axioms Thomson.EarlyJet.Kro.Joint.Bank.level4
