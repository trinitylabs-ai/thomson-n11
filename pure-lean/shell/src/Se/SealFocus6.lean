import SealFocus5
import CurveReal725
import CvSet0206
import CvSet0288
import CvSet0397
import CvSet0408
import CvSet0527
import CvSet0652
import CvSet0779
import CvSet1650
import CvSet3198
namespace FocusApplied6
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a206 : Wide.Checked F206.row F206.src := Wide.fromGoal (Curve725.sound F206.verified)
theorem a288 : Wide.Checked F288.row F288.src := Wide.fromGoal (Curve725.sound F288.verified)
theorem a397 : Wide.Checked F397.row F397.src := Wide.fromGoal (Curve725.sound F397.verified)
theorem a408 : Wide.Checked F408.row F408.src := Wide.fromGoal (Curve725.sound F408.verified)
theorem a527 : Wide.Checked F527.row F527.src := Wide.fromGoal (Curve725.sound F527.verified)
theorem a652 : Wide.Checked F652.row F652.src := Wide.fromGoal (Curve725.sound F652.verified)
theorem a779 : Wide.Checked F779.row F779.src := Wide.fromGoal (Curve725.sound F779.verified)
theorem a1650 : Wide.Checked F1650.row F1650.src := Wide.fromGoal (Curve725.sound F1650.verified)
theorem a3198 : Wide.Checked F3198.row F3198.src := Wide.fromGoal (Curve725.sound F3198.verified)
theorem all : (((Wide.Checked F206.row F206.src ∧ Wide.Checked F288.row F288.src) ∧ (Wide.Checked F397.row F397.src ∧ Wide.Checked F408.row F408.src)) ∧ ((Wide.Checked F527.row F527.src ∧ Wide.Checked F652.row F652.src) ∧ (Wide.Checked F779.row F779.src ∧ (Wide.Checked F1650.row F1650.src ∧ Wide.Checked F3198.row F3198.src)))) :=
  (And.intro (And.intro (And.intro a206 a288) (And.intro a397 a408)) (And.intro (And.intro a527 a652) (And.intro a779 (And.intro a1650 a3198))))
end FocusApplied6
#print axioms FocusApplied6.all
namespace UnsplitG725
theorem all3798 : statement all3789 ∧ statement FocusApplied6.all :=
  ⟨all3789, FocusApplied6.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3798
