import SealFocus17
import CurveReal725
import CvSet3797
import CvSet3799
namespace FocusApplied18
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a3797 : Wide.Checked F3797.row F3797.src := Wide.fromGoal (Curve725.sound F3797.verified)
theorem a3799 : Wide.Checked F3799.row F3799.src := Wide.fromGoal (Curve725.sound F3799.verified)
theorem all : (Wide.Checked F3797.row F3797.src ∧ Wide.Checked F3799.row F3799.src) :=
  (And.intro a3797 a3799)
end FocusApplied18
#print axioms FocusApplied18.all
namespace UnsplitG725
theorem all4598 : statement all4596 ∧ statement FocusApplied18.all :=
  ⟨all4596, FocusApplied18.all⟩
end UnsplitG725
#print axioms UnsplitG725.all4598
