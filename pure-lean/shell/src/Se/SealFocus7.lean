import SealFocus6
import CurveReal725
import CvSet0875
import CvSet0975
import CvSet1026
import CvSet1043
import CvSet1047
import CvSet1152
namespace FocusApplied7
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a875 : Wide.Checked F875.row F875.src := Wide.fromGoal (Curve725.sound F875.verified)
theorem a975 : Wide.Checked F975.row F975.src := Wide.fromGoal (Curve725.sound F975.verified)
theorem a1026 : Wide.Checked F1026.row F1026.src := Wide.fromGoal (Curve725.sound F1026.verified)
theorem a1043 : Wide.Checked F1043.row F1043.src := Wide.fromGoal (Curve725.sound F1043.verified)
theorem a1047 : Wide.Checked F1047.row F1047.src := Wide.fromGoal (Curve725.sound F1047.verified)
theorem a1152 : Wide.Checked F1152.row F1152.src := Wide.fromGoal (Curve725.sound F1152.verified)
theorem all : ((Wide.Checked F875.row F875.src ∧ (Wide.Checked F975.row F975.src ∧ Wide.Checked F1026.row F1026.src)) ∧ (Wide.Checked F1043.row F1043.src ∧ (Wide.Checked F1047.row F1047.src ∧ Wide.Checked F1152.row F1152.src))) :=
  (And.intro (And.intro a875 (And.intro a975 a1026)) (And.intro a1043 (And.intro a1047 a1152)))
end FocusApplied7
#print axioms FocusApplied7.all
namespace UnsplitG725
theorem all3804 : statement all3798 ∧ statement FocusApplied7.all :=
  ⟨all3798, FocusApplied7.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3804
