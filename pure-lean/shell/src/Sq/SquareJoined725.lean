import Power725All
import SquareReal725
import WBridge
import SqSet0189
import SqSet1408
import SqSet1414
import SqSet1419
import SqSet1428
import SqSet1715
import SqSet1791
import SqSet2160
import SqSet2226
import SqSet2228
import SqSet2231
import SqSet2243
import SqSet2578
import SqSet2859
import SqSet2984
import SqSet2987
import SqSet3067
import SqSet3625
import SqSet4445
import SqSet4446
import SqSet4481
import SqSet4587
namespace SquareApplied725
set_option maxHeartbeats 8500000
set_option maxRecDepth 14000
set_option Elab.async false
theorem a189 : Wide.Checked F189.row F189.src := Wide.fromGoal (Square725.sound F189.verified)
theorem a1408 : Wide.Checked F1408.row F1408.src := Wide.fromGoal (Square725.sound F1408.verified)
theorem a1414 : Wide.Checked F1414.row F1414.src := Wide.fromGoal (Square725.sound F1414.verified)
theorem a1419 : Wide.Checked F1419.row F1419.src := Wide.fromGoal (Square725.sound F1419.verified)
theorem a1428 : Wide.Checked F1428.row F1428.src := Wide.fromGoal (Square725.sound F1428.verified)
theorem a1715 : Wide.Checked F1715.row F1715.src := Wide.fromGoal (Square725.sound F1715.verified)
theorem a1791 : Wide.Checked F1791.row F1791.src := Wide.fromGoal (Square725.sound F1791.verified)
theorem a2160 : Wide.Checked F2160.row F2160.src := Wide.fromGoal (Square725.sound F2160.verified)
theorem a2226 : Wide.Checked F2226.row F2226.src := Wide.fromGoal (Square725.sound F2226.verified)
theorem a2228 : Wide.Checked F2228.row F2228.src := Wide.fromGoal (Square725.sound F2228.verified)
theorem a2231 : Wide.Checked F2231.row F2231.src := Wide.fromGoal (Square725.sound F2231.verified)
theorem a2243 : Wide.Checked F2243.row F2243.src := Wide.fromGoal (Square725.sound F2243.verified)
theorem a2578 : Wide.Checked F2578.row F2578.src := Wide.fromGoal (Square725.sound F2578.verified)
theorem a2859 : Wide.Checked F2859.row F2859.src := Wide.fromGoal (Square725.sound F2859.verified)
theorem a2984 : Wide.Checked F2984.row F2984.src := Wide.fromGoal (Square725.sound F2984.verified)
theorem a2987 : Wide.Checked F2987.row F2987.src := Wide.fromGoal (Square725.sound F2987.verified)
theorem a3067 : Wide.Checked F3067.row F3067.src := Wide.fromGoal (Square725.sound F3067.verified)
theorem a3625 : Wide.Checked F3625.row F3625.src := Wide.fromGoal (Square725.sound F3625.verified)
theorem a4445 : Wide.Checked F4445.row F4445.src := Wide.fromGoal (Square725.sound F4445.verified)
theorem a4446 : Wide.Checked F4446.row F4446.src := Wide.fromGoal (Square725.sound F4446.verified)
theorem a4481 : Wide.Checked F4481.row F4481.src := Wide.fromGoal (Square725.sound F4481.verified)
theorem a4587 : Wide.Checked F4587.row F4587.src := Wide.fromGoal (Square725.sound F4587.verified)
theorem all : ((((Wide.Checked F189.row F189.src ∧ Wide.Checked F1408.row F1408.src) ∧ (Wide.Checked F1414.row F1414.src ∧ (Wide.Checked F1419.row F1419.src ∧ Wide.Checked F1428.row F1428.src))) ∧ ((Wide.Checked F1715.row F1715.src ∧ (Wide.Checked F1791.row F1791.src ∧ Wide.Checked F2160.row F2160.src)) ∧ (Wide.Checked F2226.row F2226.src ∧ (Wide.Checked F2228.row F2228.src ∧ Wide.Checked F2231.row F2231.src)))) ∧ (((Wide.Checked F2243.row F2243.src ∧ Wide.Checked F2578.row F2578.src) ∧ (Wide.Checked F2859.row F2859.src ∧ (Wide.Checked F2984.row F2984.src ∧ Wide.Checked F2987.row F2987.src))) ∧ ((Wide.Checked F3067.row F3067.src ∧ (Wide.Checked F3625.row F3625.src ∧ Wide.Checked F4445.row F4445.src)) ∧ (Wide.Checked F4446.row F4446.src ∧ (Wide.Checked F4481.row F4481.src ∧ Wide.Checked F4587.row F4587.src))))) :=
  (And.intro (And.intro (And.intro (And.intro a189 a1408) (And.intro a1414 (And.intro a1419 a1428))) (And.intro (And.intro a1715 (And.intro a1791 a2160)) (And.intro a2226 (And.intro a2228 a2231)))) (And.intro (And.intro (And.intro a2243 a2578) (And.intro a2859 (And.intro a2984 a2987))) (And.intro (And.intro a3067 (And.intro a3625 a4445)) (And.intro a4446 (And.intro a4481 a4587)))))
end SquareApplied725
#print axioms SquareApplied725.all

namespace UnsplitG725
set_option maxRecDepth 29000
set_option maxHeartbeats 9500000
theorem all3729 : statement all3707 ∧ statement SquareApplied725.all :=
  ⟨all3707, SquareApplied725.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3729
