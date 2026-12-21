import SealFocus18
import CurveReal725
import CvSet3838
import CvSet3849
import CvSet3881
import CvSet3992
import CvSet4009
import CvSet4055
import CvSet4103
import CvSet4108
import CvSet4178
import CvSet4234
import CvSet4238
import CvSet4310
import CvSet4311
import CvSet4314
import CvSet4319
import CvSet4323
import CvSet4344
import CvSet4383
import CvSet4398
import CvSet4399
import CvSet4403
import CvSet4460
import CvSet4593
namespace FocusApplied19
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a3838 : Wide.Checked F3838.row F3838.src := Wide.fromGoal (Curve725.sound F3838.verified)
theorem a3849 : Wide.Checked F3849.row F3849.src := Wide.fromGoal (Curve725.sound F3849.verified)
theorem a3881 : Wide.Checked F3881.row F3881.src := Wide.fromGoal (Curve725.sound F3881.verified)
theorem a3992 : Wide.Checked F3992.row F3992.src := Wide.fromGoal (Curve725.sound F3992.verified)
theorem a4009 : Wide.Checked F4009.row F4009.src := Wide.fromGoal (Curve725.sound F4009.verified)
theorem a4055 : Wide.Checked F4055.row F4055.src := Wide.fromGoal (Curve725.sound F4055.verified)
theorem a4103 : Wide.Checked F4103.row F4103.src := Wide.fromGoal (Curve725.sound F4103.verified)
theorem a4108 : Wide.Checked F4108.row F4108.src := Wide.fromGoal (Curve725.sound F4108.verified)
theorem a4178 : Wide.Checked F4178.row F4178.src := Wide.fromGoal (Curve725.sound F4178.verified)
theorem a4234 : Wide.Checked F4234.row F4234.src := Wide.fromGoal (Curve725.sound F4234.verified)
theorem a4238 : Wide.Checked F4238.row F4238.src := Wide.fromGoal (Curve725.sound F4238.verified)
theorem a4310 : Wide.Checked F4310.row F4310.src := Wide.fromGoal (Curve725.sound F4310.verified)
theorem a4311 : Wide.Checked F4311.row F4311.src := Wide.fromGoal (Curve725.sound F4311.verified)
theorem a4314 : Wide.Checked F4314.row F4314.src := Wide.fromGoal (Curve725.sound F4314.verified)
theorem a4319 : Wide.Checked F4319.row F4319.src := Wide.fromGoal (Curve725.sound F4319.verified)
theorem a4323 : Wide.Checked F4323.row F4323.src := Wide.fromGoal (Curve725.sound F4323.verified)
theorem a4344 : Wide.Checked F4344.row F4344.src := Wide.fromGoal (Curve725.sound F4344.verified)
theorem a4383 : Wide.Checked F4383.row F4383.src := Wide.fromGoal (Curve725.sound F4383.verified)
theorem a4398 : Wide.Checked F4398.row F4398.src := Wide.fromGoal (Curve725.sound F4398.verified)
theorem a4399 : Wide.Checked F4399.row F4399.src := Wide.fromGoal (Curve725.sound F4399.verified)
theorem a4403 : Wide.Checked F4403.row F4403.src := Wide.fromGoal (Curve725.sound F4403.verified)
theorem a4460 : Wide.Checked F4460.row F4460.src := Wide.fromGoal (Curve725.sound F4460.verified)
theorem a4593 : Wide.Checked F4593.row F4593.src := Wide.fromGoal (Curve725.sound F4593.verified)
theorem all : ((((Wide.Checked F3838.row F3838.src ∧ Wide.Checked F3849.row F3849.src) ∧ (Wide.Checked F3881.row F3881.src ∧ (Wide.Checked F3992.row F3992.src ∧ Wide.Checked F4009.row F4009.src))) ∧ ((Wide.Checked F4055.row F4055.src ∧ (Wide.Checked F4103.row F4103.src ∧ Wide.Checked F4108.row F4108.src)) ∧ (Wide.Checked F4178.row F4178.src ∧ (Wide.Checked F4234.row F4234.src ∧ Wide.Checked F4238.row F4238.src)))) ∧ (((Wide.Checked F4310.row F4310.src ∧ (Wide.Checked F4311.row F4311.src ∧ Wide.Checked F4314.row F4314.src)) ∧ (Wide.Checked F4319.row F4319.src ∧ (Wide.Checked F4323.row F4323.src ∧ Wide.Checked F4344.row F4344.src))) ∧ ((Wide.Checked F4383.row F4383.src ∧ (Wide.Checked F4398.row F4398.src ∧ Wide.Checked F4399.row F4399.src)) ∧ (Wide.Checked F4403.row F4403.src ∧ (Wide.Checked F4460.row F4460.src ∧ Wide.Checked F4593.row F4593.src))))) :=
  (And.intro (And.intro (And.intro (And.intro a3838 a3849) (And.intro a3881 (And.intro a3992 a4009))) (And.intro (And.intro a4055 (And.intro a4103 a4108)) (And.intro a4178 (And.intro a4234 a4238)))) (And.intro (And.intro (And.intro a4310 (And.intro a4311 a4314)) (And.intro a4319 (And.intro a4323 a4344))) (And.intro (And.intro a4383 (And.intro a4398 a4399)) (And.intro a4403 (And.intro a4460 a4593)))))
end FocusApplied19
#print axioms FocusApplied19.all
namespace UnsplitG725
theorem all4621 : statement all4598 ∧ statement FocusApplied19.all :=
  ⟨all4598, FocusApplied19.all⟩
end UnsplitG725
#print axioms UnsplitG725.all4621
