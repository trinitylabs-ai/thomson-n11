import SealFocus3
import CurveReal725
import SqSet0327
import SqSet0334
import SqSet0368
import SqSet0378
import SqSet0380
import CvSet1120
import CvSet1129
import CvSet1726
import CvSet3546
namespace FocusApplied4
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a327 : Wide.Checked F327.row F327.src := Wide.fromGoal (Square725.sound F327.verified)
theorem a334 : Wide.Checked F334.row F334.src := Wide.fromGoal (Square725.sound F334.verified)
theorem a368 : Wide.Checked F368.row F368.src := Wide.fromGoal (Square725.sound F368.verified)
theorem a378 : Wide.Checked F378.row F378.src := Wide.fromGoal (Square725.sound F378.verified)
theorem a380 : Wide.Checked F380.row F380.src := Wide.fromGoal (Square725.sound F380.verified)
theorem a1120 : Wide.Checked F1120.row F1120.src := Wide.fromGoal (Curve725.sound F1120.verified)
theorem a1129 : Wide.Checked F1129.row F1129.src := Wide.fromGoal (Curve725.sound F1129.verified)
theorem a1726 : Wide.Checked F1726.row F1726.src := Wide.fromGoal (Curve725.sound F1726.verified)
theorem a3546 : Wide.Checked F3546.row F3546.src := Wide.fromGoal (Curve725.sound F3546.verified)
theorem all : (((Wide.Checked F327.row F327.src ∧ Wide.Checked F334.row F334.src) ∧ (Wide.Checked F368.row F368.src ∧ Wide.Checked F378.row F378.src)) ∧ ((Wide.Checked F380.row F380.src ∧ Wide.Checked F1120.row F1120.src) ∧ (Wide.Checked F1129.row F1129.src ∧ (Wide.Checked F1726.row F1726.src ∧ Wide.Checked F3546.row F3546.src)))) :=
  (And.intro (And.intro (And.intro a327 a334) (And.intro a368 a378)) (And.intro (And.intro a380 a1120) (And.intro a1129 (And.intro a1726 a3546))))
end FocusApplied4
#print axioms FocusApplied4.all
namespace UnsplitG725
theorem all3787 : statement all3778 ∧ statement FocusApplied4.all :=
  ⟨all3778, FocusApplied4.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3787
