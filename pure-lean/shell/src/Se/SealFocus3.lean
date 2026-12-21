import SealFocus2
import CurveReal725
import SqSet0010
import SqSet0074
import SqSet0083
import SqSet0084
import SqSet0422
import SqSet0905
import SqSet1189
import SqSet2103
import SqSet2118
import CvSet2873
import CvSet3561
import CvSet3883
import SqSet4018
import SqSet4377
namespace FocusApplied3
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a10 : Wide.Checked F10.row F10.src := Wide.fromGoal (Square725.sound F10.verified)
theorem a74 : Wide.Checked F74.row F74.src := Wide.fromGoal (Square725.sound F74.verified)
theorem a83 : Wide.Checked F83.row F83.src := Wide.fromGoal (Square725.sound F83.verified)
theorem a84 : Wide.Checked F84.row F84.src := Wide.fromGoal (Square725.sound F84.verified)
theorem a422 : Wide.Checked F422.row F422.src := Wide.fromGoal (Square725.sound F422.verified)
theorem a905 : Wide.Checked F905.row F905.src := Wide.fromGoal (Square725.sound F905.verified)
theorem a1189 : Wide.Checked F1189.row F1189.src := Wide.fromGoal (Square725.sound F1189.verified)
theorem a2103 : Wide.Checked F2103.row F2103.src := Wide.fromGoal (Square725.sound F2103.verified)
theorem a2118 : Wide.Checked F2118.row F2118.src := Wide.fromGoal (Square725.sound F2118.verified)
theorem a2873 : Wide.Checked F2873.row F2873.src := Wide.fromGoal (Curve725.sound F2873.verified)
theorem a3561 : Wide.Checked F3561.row F3561.src := Wide.fromGoal (Curve725.sound F3561.verified)
theorem a3883 : Wide.Checked F3883.row F3883.src := Wide.fromGoal (Curve725.sound F3883.verified)
theorem a4018 : Wide.Checked F4018.row F4018.src := Wide.fromGoal (Square725.sound F4018.verified)
theorem a4377 : Wide.Checked F4377.row F4377.src := Wide.fromGoal (Square725.sound F4377.verified)
theorem all : (((Wide.Checked F10.row F10.src ∧ (Wide.Checked F74.row F74.src ∧ Wide.Checked F83.row F83.src)) ∧ ((Wide.Checked F84.row F84.src ∧ Wide.Checked F422.row F422.src) ∧ (Wide.Checked F905.row F905.src ∧ Wide.Checked F1189.row F1189.src))) ∧ ((Wide.Checked F2103.row F2103.src ∧ (Wide.Checked F2118.row F2118.src ∧ Wide.Checked F2873.row F2873.src)) ∧ ((Wide.Checked F3561.row F3561.src ∧ Wide.Checked F3883.row F3883.src) ∧ (Wide.Checked F4018.row F4018.src ∧ Wide.Checked F4377.row F4377.src)))) :=
  (And.intro (And.intro (And.intro a10 (And.intro a74 a83)) (And.intro (And.intro a84 a422) (And.intro a905 a1189))) (And.intro (And.intro a2103 (And.intro a2118 a2873)) (And.intro (And.intro a3561 a3883) (And.intro a4018 a4377))))
end FocusApplied3
#print axioms FocusApplied3.all
namespace UnsplitG725
theorem all3778 : statement all3764 ∧ statement FocusApplied3.all :=
  ⟨all3764, FocusApplied3.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3778
