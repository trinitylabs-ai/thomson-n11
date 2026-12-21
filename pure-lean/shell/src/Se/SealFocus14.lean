import SealFocus13
import CurveReal725
import CvSet4118
import CvSet4159
import CvSet4185
import CvSet4213
import CvSet4241
import CvSet4248
import CvSet4253
import CvSet4260
import CvSet4289
import CvSet4293
import CvSet4309
import CvSet4355
import CvSet4368
import CvSet4382
import CvSet4419
import CvSet4512
import CvSet4557
import CvSet4562
import CvSet4578
import CvSet4600
namespace FocusApplied14
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a4118 : Wide.Checked F4118.row F4118.src := Wide.fromGoal (Curve725.sound F4118.verified)
theorem a4159 : Wide.Checked F4159.row F4159.src := Wide.fromGoal (Curve725.sound F4159.verified)
theorem a4185 : Wide.Checked F4185.row F4185.src := Wide.fromGoal (Curve725.sound F4185.verified)
theorem a4213 : Wide.Checked F4213.row F4213.src := Wide.fromGoal (Curve725.sound F4213.verified)
theorem a4241 : Wide.Checked F4241.row F4241.src := Wide.fromGoal (Curve725.sound F4241.verified)
theorem a4248 : Wide.Checked F4248.row F4248.src := Wide.fromGoal (Curve725.sound F4248.verified)
theorem a4253 : Wide.Checked F4253.row F4253.src := Wide.fromGoal (Curve725.sound F4253.verified)
theorem a4260 : Wide.Checked F4260.row F4260.src := Wide.fromGoal (Curve725.sound F4260.verified)
theorem a4289 : Wide.Checked F4289.row F4289.src := Wide.fromGoal (Curve725.sound F4289.verified)
theorem a4293 : Wide.Checked F4293.row F4293.src := Wide.fromGoal (Curve725.sound F4293.verified)
theorem a4309 : Wide.Checked F4309.row F4309.src := Wide.fromGoal (Curve725.sound F4309.verified)
theorem a4355 : Wide.Checked F4355.row F4355.src := Wide.fromGoal (Curve725.sound F4355.verified)
theorem a4368 : Wide.Checked F4368.row F4368.src := Wide.fromGoal (Curve725.sound F4368.verified)
theorem a4382 : Wide.Checked F4382.row F4382.src := Wide.fromGoal (Curve725.sound F4382.verified)
theorem a4419 : Wide.Checked F4419.row F4419.src := Wide.fromGoal (Curve725.sound F4419.verified)
theorem a4512 : Wide.Checked F4512.row F4512.src := Wide.fromGoal (Curve725.sound F4512.verified)
theorem a4557 : Wide.Checked F4557.row F4557.src := Wide.fromGoal (Curve725.sound F4557.verified)
theorem a4562 : Wide.Checked F4562.row F4562.src := Wide.fromGoal (Curve725.sound F4562.verified)
theorem a4578 : Wide.Checked F4578.row F4578.src := Wide.fromGoal (Curve725.sound F4578.verified)
theorem a4600 : Wide.Checked F4600.row F4600.src := Wide.fromGoal (Curve725.sound F4600.verified)
theorem all : ((((Wide.Checked F4118.row F4118.src ∧ Wide.Checked F4159.row F4159.src) ∧ (Wide.Checked F4185.row F4185.src ∧ (Wide.Checked F4213.row F4213.src ∧ Wide.Checked F4241.row F4241.src))) ∧ ((Wide.Checked F4248.row F4248.src ∧ Wide.Checked F4253.row F4253.src) ∧ (Wide.Checked F4260.row F4260.src ∧ (Wide.Checked F4289.row F4289.src ∧ Wide.Checked F4293.row F4293.src)))) ∧ (((Wide.Checked F4309.row F4309.src ∧ Wide.Checked F4355.row F4355.src) ∧ (Wide.Checked F4368.row F4368.src ∧ (Wide.Checked F4382.row F4382.src ∧ Wide.Checked F4419.row F4419.src))) ∧ ((Wide.Checked F4512.row F4512.src ∧ Wide.Checked F4557.row F4557.src) ∧ (Wide.Checked F4562.row F4562.src ∧ (Wide.Checked F4578.row F4578.src ∧ Wide.Checked F4600.row F4600.src))))) :=
  (And.intro (And.intro (And.intro (And.intro a4118 a4159) (And.intro a4185 (And.intro a4213 a4241))) (And.intro (And.intro a4248 a4253) (And.intro a4260 (And.intro a4289 a4293)))) (And.intro (And.intro (And.intro a4309 a4355) (And.intro a4368 (And.intro a4382 a4419))) (And.intro (And.intro a4512 a4557) (And.intro a4562 (And.intro a4578 a4600)))))
end FocusApplied14
#print axioms FocusApplied14.all
namespace UnsplitG725
theorem all4298 : statement all4278 ∧ statement FocusApplied14.all :=
  ⟨all4278, FocusApplied14.all⟩
end UnsplitG725
#print axioms UnsplitG725.all4298
namespace Thomson.Graph18.Joined.Concrete725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725
set_option maxHeartbeats 26000000
set_option maxRecDepth 27000
set_option Elab.async false
def chart3 : Route725.Chart := toChart fun z j =>
(if z < 634 then (if z < 315 then (if z < 148 then (if z < 37 then (if z < 14 then ⟨⟨⟨F425.row,F425.src,rfl,FocusApplied12.a425⟩, decide (j ≠ 2),0,1,2⟩,
⟨⟨F2758.row,F2758.src,rfl,FocusApplied13.a2758⟩, decide (j ≠ 2),0,1,2⟩,
⟨⟨F4241.row,F4241.src,rfl,FocusApplied14.a4241⟩, decide (j ≠ 2),0,1,2⟩⟩ else (if z < 26 then ⟨⟨⟨F1040.row,F1040.src,rfl,FocusApplied12.a1040⟩, decide (j ≠ 3),3,1,4⟩,
⟨⟨F2777.row,F2777.src,rfl,FocusApplied13.a2777⟩, decide (j ≠ 1),1,3,4⟩,
⟨⟨F4289.row,F4289.src,rfl,FocusApplied14.a4289⟩, decide (j ≠ 1),1,3,4⟩⟩ else ⟨⟨⟨F530.row,F530.src,rfl,FocusApplied12.a530⟩, decide (j ≠ 2),0,5,6⟩,
⟨⟨F2651.row,F2651.src,rfl,FocusApplied13.a2651⟩, decide (j ≠ 4),5,0,6⟩,
⟨⟨F4038.row,F4038.src,rfl,FocusApplied13.a4038⟩, decide (j ≠ 4),5,0,6⟩⟩)) else (if z < 123 then ⟨⟨⟨F570.row,F570.src,rfl,FocusApplied12.a570⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨F2710.row,F2710.src,rfl,FocusApplied13.a2710⟩, decide (j ≠ 4),5,3,7⟩,
⟨⟨F3970.row,F3970.src,rfl,FocusApplied13.a3970⟩, decide (j ≠ 4),5,3,7⟩⟩ else (if z < 124 then ⟨⟨⟨F1153.row,F1153.src,rfl,FocusApplied12.a1153⟩, decide (j ≠ 2),2,1,0⟩,
⟨⟨F3056.row,F3056.src,rfl,FocusApplied13.a3056⟩, decide (j ≠ 0),1,2,0⟩,
⟨⟨F4368.row,F4368.src,rfl,FocusApplied14.a4368⟩, decide (j ≠ 0),1,2,0⟩⟩ else ⟨⟨⟨F1117.row,F1117.src,rfl,FocusApplied12.a1117⟩, decide (j ≠ 3),4,1,3⟩,
⟨⟨F2796.row,F2796.src,rfl,FocusApplied13.a2796⟩, decide (j ≠ 0),1,4,3⟩,
⟨⟨F3517.row,F3517.src,rfl,FocusApplied13.a3517⟩, decide (j ≠ 3),4,1,3⟩⟩))) else (if z < 246 then (if z < 159 then ⟨⟨⟨F470.row,F470.src,rfl,FocusApplied12.a470⟩, decide (j ≠ 5),8,2,9⟩,
⟨⟨F2686.row,F2686.src,rfl,FocusApplied13.a2686⟩, decide (j ≠ 2),2,8,9⟩,
⟨⟨F3389.row,F3389.src,rfl,FocusApplied13.a3389⟩, decide (j ≠ 2),2,8,9⟩⟩ else (if z < 243 then ⟨⟨⟨F462.row,F462.src,rfl,FocusApplied12.a462⟩, decide (j ≠ 3),4,8,10⟩,
⟨⟨F1996.row,F1996.src,rfl,FocusApplied13.a1996⟩, decide (j ≠ 3),4,8,10⟩,
⟨⟨F4005.row,F4005.src,rfl,FocusApplied13.a4005⟩, decide (j ≠ 5),8,4,10⟩⟩ else ⟨⟨⟨F291.row,F291.src,rfl,FocusApplied12.a291⟩, decide (j ≠ 1),2,0,1⟩,
⟨⟨F2485.row,F2485.src,rfl,FocusApplied13.a2485⟩, decide (j ≠ 1),2,0,1⟩,
⟨⟨F3344.row,F3344.src,rfl,FocusApplied13.a3344⟩, decide (j ≠ 0),0,2,1⟩⟩)) else (if z < 292 then (if z < 258 then ⟨⟨⟨F99.row,F99.src,rfl,FocusApplied12.a99⟩, decide (j ≠ 0),0,6,5⟩,
⟨⟨F2790.row,F2790.src,rfl,FocusApplied13.a2790⟩, decide (j ≠ 0),0,6,5⟩,
⟨⟨F4013.row,F4013.src,rfl,FocusApplied13.a4013⟩, decide (j ≠ 4),6,0,5⟩⟩ else ⟨⟨⟨F1343.row,F1343.src,rfl,FocusApplied13.a1343⟩, decide (j ≠ 5),9,2,8⟩,
⟨⟨F1704.row,F1704.src,rfl,FocusApplied13.a1704⟩, decide (j ≠ 1),2,9,8⟩,
⟨⟨F3213.row,F3213.src,rfl,FocusApplied13.a3213⟩, decide (j ≠ 5),9,2,8⟩⟩) else (if z < 304 then ⟨⟨⟨F34.row,F34.src,rfl,FocusApplied12.a34⟩, decide (j ≠ 4),6,11,12⟩,
⟨⟨F3035.row,F3035.src,rfl,FocusApplied13.a3035⟩, decide (j ≠ 4),6,11,12⟩,
⟨⟨F3363.row,F3363.src,rfl,FocusApplied13.a3363⟩, decide (j ≠ 4),6,11,12⟩⟩ else ⟨⟨⟨F1037.row,F1037.src,rfl,FocusApplied12.a1037⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨F2471.row,F2471.src,rfl,FocusApplied13.a2471⟩, decide (j ≠ 5),9,13,14⟩,
⟨⟨F4118.row,F4118.src,rfl,FocusApplied14.a4118⟩, decide (j ≠ 5),9,13,14⟩⟩)))) else (if z < 486 then (if z < 379 then (if z < 364 then ⟨⟨⟨F464.row,F464.src,rfl,FocusApplied12.a464⟩, decide (j ≠ 6),11,13,15⟩,
⟨⟨F2847.row,F2847.src,rfl,FocusApplied13.a2847⟩, decide (j ≠ 6),11,13,15⟩,
⟨⟨F4248.row,F4248.src,rfl,FocusApplied14.a4248⟩, decide (j ≠ 6),11,13,15⟩⟩ else (if z < 367 then ⟨⟨⟨F293.row,F293.src,rfl,FocusApplied12.a293⟩, decide (j ≠ 0),3,4,1⟩,
⟨⟨F2613.row,F2613.src,rfl,FocusApplied13.a2613⟩, decide (j ≠ 0),3,4,1⟩,
⟨⟨F3846.row,F3846.src,rfl,FocusApplied13.a3846⟩, decide (j ≠ 0),3,4,1⟩⟩ else ⟨⟨⟨F1061.row,F1061.src,rfl,FocusApplied12.a1061⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨F2830.row,F2830.src,rfl,FocusApplied13.a2830⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨F4253.row,F4253.src,rfl,FocusApplied14.a4253⟩, decide (j ≠ 0),3,7,5⟩⟩)) else (if z < 427 then (if z < 415 then ⟨⟨⟨F1535.row,F1535.src,rfl,FocusApplied13.a1535⟩, decide (j ≠ 5),10,4,8⟩,
⟨⟨F2184.row,F2184.src,rfl,FocusApplied13.a2184⟩, decide (j ≠ 5),10,4,8⟩,
⟨⟨F3217.row,F3217.src,rfl,FocusApplied13.a3217⟩, decide (j ≠ 5),10,4,8⟩⟩ else ⟨⟨⟨F809.row,F809.src,rfl,FocusApplied12.a809⟩, decide (j ≠ 4),7,16,17⟩,
⟨⟨F2576.row,F2576.src,rfl,FocusApplied13.a2576⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨F3903.row,F3903.src,rfl,FocusApplied13.a3903⟩, decide (j ≠ 8),16,7,17⟩⟩) else (if z < 460 then ⟨⟨⟨F1012.row,F1012.src,rfl,FocusApplied12.a1012⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨F2495.row,F2495.src,rfl,FocusApplied13.a2495⟩, decide (j ≠ 5),10,18,19⟩,
⟨⟨F3486.row,F3486.src,rfl,FocusApplied13.a3486⟩, decide (j ≠ 9),18,10,19⟩⟩ else ⟨⟨⟨F434.row,F434.src,rfl,FocusApplied12.a434⟩, decide (j ≠ 9),18,16,20⟩,
⟨⟨F2817.row,F2817.src,rfl,FocusApplied13.a2817⟩, decide (j ≠ 8),16,18,20⟩,
⟨⟨F3224.row,F3224.src,rfl,FocusApplied13.a3224⟩, decide (j ≠ 8),16,18,20⟩⟩))) else (if z < 525 then (if z < 487 then ⟨⟨⟨F154.row,F154.src,rfl,FocusApplied12.a154⟩, decide (j ≠ 0),5,6,0⟩,
⟨⟨F2670.row,F2670.src,rfl,FocusApplied13.a2670⟩, decide (j ≠ 2),6,5,0⟩,
⟨⟨F4213.row,F4213.src,rfl,FocusApplied14.a4213⟩, decide (j ≠ 0),5,6,0⟩⟩ else (if z < 512 then ⟨⟨⟨F1364.row,F1364.src,rfl,FocusApplied13.a1364⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨F2021.row,F2021.src,rfl,FocusApplied13.a2021⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨F4562.row,F4562.src,rfl,FocusApplied14.a4562⟩, decide (j ≠ 0),5,7,3⟩⟩ else ⟨⟨⟨F1248.row,F1248.src,rfl,FocusApplied13.a1248⟩, decide (j ≠ 2),6,12,11⟩,
⟨⟨F1689.row,F1689.src,rfl,FocusApplied13.a1689⟩, decide (j ≠ 2),6,12,11⟩,
⟨⟨F4578.row,F4578.src,rfl,FocusApplied14.a4578⟩, decide (j ≠ 6),12,6,11⟩⟩)) else (if z < 618 then (if z < 558 then ⟨⟨⟨F137.row,F137.src,rfl,FocusApplied12.a137⟩, decide (j ≠ 3),7,17,16⟩,
⟨⟨F2046.row,F2046.src,rfl,FocusApplied13.a2046⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨F4293.row,F4293.src,rfl,FocusApplied14.a4293⟩, decide (j ≠ 3),7,17,16⟩⟩ else ⟨⟨⟨F1354.row,F1354.src,rfl,FocusApplied13.a1354⟩, decide (j ≠ 6),12,17,21⟩,
⟨⟨F2044.row,F2044.src,rfl,FocusApplied13.a2044⟩, decide (j ≠ 8),17,12,21⟩,
⟨⟨F4382.row,F4382.src,rfl,FocusApplied14.a4382⟩, decide (j ≠ 8),17,12,21⟩⟩) else (if z < 619 then ⟨⟨⟨F1094.row,F1094.src,rfl,FocusApplied12.a1094⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨F1945.row,F1945.src,rfl,FocusApplied13.a1945⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨F4557.row,F4557.src,rfl,FocusApplied14.a4557⟩, decide (j ≠ 2),9,8,2⟩⟩ else ⟨⟨⟨F445.row,F445.src,rfl,FocusApplied12.a445⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨F1896.row,F1896.src,rfl,FocusApplied13.a1896⟩, decide (j ≠ 3),10,8,4⟩,
⟨⟨F4185.row,F4185.src,rfl,FocusApplied14.a4185⟩, decide (j ≠ 3),10,8,4⟩⟩))))) else (if z < 1005 then (if z < 778 then (if z < 714 then (if z < 647 then ⟨⟨⟨F1035.row,F1035.src,rfl,FocusApplied12.a1035⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨F1926.row,F1926.src,rfl,FocusApplied13.a1926⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨F3462.row,F3462.src,rfl,FocusApplied13.a3462⟩, decide (j ≠ 2),9,14,13⟩⟩ else (if z < 692 then ⟨⟨⟨F999.row,F999.src,rfl,FocusApplied12.a999⟩, decide (j ≠ 3),10,19,18⟩,
⟨⟨F1940.row,F1940.src,rfl,FocusApplied13.a1940⟩, decide (j ≠ 3),10,19,18⟩,
⟨⟨F3526.row,F3526.src,rfl,FocusApplied13.a3526⟩, decide (j ≠ 3),10,19,18⟩⟩ else ⟨⟨⟨F64.row,F64.src,rfl,FocusApplied12.a64⟩, decide (j ≠ 10),22,14,23⟩,
⟨⟨F2553.row,F2553.src,rfl,FocusApplied13.a2553⟩, decide (j ≠ 7),14,22,23⟩,
⟨⟨F4114.row,F4114.src,rfl,FocusApplied13.a4114⟩, decide (j ≠ 10),22,14,23⟩⟩)) else (if z < 752 then ⟨⟨⟨F341.row,F341.src,rfl,FocusApplied12.a341⟩, decide (j ≠ 10),22,19,24⟩,
⟨⟨F1953.row,F1953.src,rfl,FocusApplied13.a1953⟩, decide (j ≠ 10),22,19,24⟩,
⟨⟨F3196.row,F3196.src,rfl,FocusApplied13.a3196⟩, decide (j ≠ 9),19,22,24⟩⟩ else (if z < 755 then ⟨⟨⟨F1262.row,F1262.src,rfl,FocusApplied13.a1262⟩, decide (j ≠ 4),12,11,6⟩,
⟨⟨F2681.row,F2681.src,rfl,FocusApplied13.a2681⟩, decide (j ≠ 2),11,12,6⟩,
⟨⟨F3232.row,F3232.src,rfl,FocusApplied13.a3232⟩, decide (j ≠ 2),11,12,6⟩⟩ else ⟨⟨⟨F40.row,F40.src,rfl,PowerG725M4.a40⟩, decide (j ≠ 7),15,11,13⟩,
⟨⟨F2579.row,F2579.src,rfl,FocusApplied13.a2579⟩, decide (j ≠ 7),15,11,13⟩,
⟨⟨F4512.row,F4512.src,rfl,FocusApplied14.a4512⟩, decide (j ≠ 7),15,11,13⟩⟩))) else (if z < 874 then (if z < 813 then ⟨⟨⟨F423.row,F423.src,rfl,FocusApplied12.a423⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨F1881.row,F1881.src,rfl,FocusApplied13.a1881⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨F3951.row,F3951.src,rfl,FocusApplied13.a3951⟩, decide (j ≠ 4),12,21,17⟩⟩ else (if z < 824 then ⟨⟨⟨F766.row,F766.src,rfl,FocusApplied12.a766⟩, decide (j ≠ 10),25,15,23⟩,
⟨⟨F2700.row,F2700.src,rfl,FocusApplied13.a2700⟩, decide (j ≠ 7),15,25,23⟩,
⟨⟨F3863.row,F3863.src,rfl,FocusApplied13.a3863⟩, decide (j ≠ 10),25,15,23⟩⟩ else ⟨⟨⟨F1485.row,F1485.src,rfl,FocusApplied13.a1485⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨F2900.row,F2900.src,rfl,FocusApplied13.a2900⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨F3999.row,F3999.src,rfl,FocusApplied13.a3999⟩, decide (j ≠ 10),25,21,26⟩⟩)) else (if z < 912 then (if z < 875 then ⟨⟨⟨F1268.row,F1268.src,rfl,FocusApplied13.a1268⟩, decide (j ≠ 2),13,14,9⟩,
⟨⟨F2060.row,F2060.src,rfl,FocusApplied13.a2060⟩, decide (j ≠ 2),13,14,9⟩,
⟨⟨F3574.row,F3574.src,rfl,FocusApplied13.a3574⟩, decide (j ≠ 2),13,14,9⟩⟩ else ⟨⟨⟨F1157.row,F1157.src,rfl,FocusApplied12.a1157⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨F1705.row,F1705.src,rfl,FocusApplied13.a1705⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨F3566.row,F3566.src,rfl,FocusApplied13.a3566⟩, decide (j ≠ 6),15,13,11⟩⟩) else (if z < 923 then ⟨⟨⟨F1304.row,F1304.src,rfl,FocusApplied13.a1304⟩, decide (j ≠ 10),23,14,22⟩,
⟨⟨F1709.row,F1709.src,rfl,FocusApplied13.a1709⟩, decide (j ≠ 10),23,14,22⟩,
⟨⟨F3611.row,F3611.src,rfl,FocusApplied13.a3611⟩, decide (j ≠ 10),23,14,22⟩⟩ else ⟨⟨⟨F1118.row,F1118.src,rfl,FocusApplied12.a1118⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨F2095.row,F2095.src,rfl,FocusApplied13.a2095⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨F3590.row,F3590.src,rfl,FocusApplied13.a3590⟩, decide (j ≠ 6),15,23,25⟩⟩)))) else (if z < 1154 then (if z < 1044 then (if z < 1010 then ⟨⟨⟨F566.row,F566.src,rfl,FocusApplied12.a566⟩, decide (j ≠ 3),16,17,7⟩,
⟨⟨F2754.row,F2754.src,rfl,FocusApplied13.a2754⟩, decide (j ≠ 4),17,16,7⟩,
⟨⟨F4600.row,F4600.src,rfl,FocusApplied14.a4600⟩, decide (j ≠ 4),17,16,7⟩⟩ else (if z < 1018 then ⟨⟨⟨F811.row,F811.src,rfl,FocusApplied12.a811⟩, decide (j ≠ 9),20,16,18⟩,
⟨⟨F2693.row,F2693.src,rfl,FocusApplied13.a2693⟩, decide (j ≠ 9),20,16,18⟩,
⟨⟨F3886.row,F3886.src,rfl,FocusApplied13.a3886⟩, decide (j ≠ 3),16,20,18⟩⟩ else ⟨⟨⟨F987.row,F987.src,rfl,FocusApplied12.a987⟩, decide (j ≠ 6),21,17,12⟩,
⟨⟨F1949.row,F1949.src,rfl,FocusApplied13.a1949⟩, decide (j ≠ 4),17,21,12⟩,
⟨⟨F3430.row,F3430.src,rfl,FocusApplied13.a3430⟩, decide (j ≠ 6),21,17,12⟩⟩)) else (if z < 1127 then (if z < 1077 then ⟨⟨⟨F919.row,F919.src,rfl,FocusApplied12.a919⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨F2108.row,F2108.src,rfl,FocusApplied13.a2108⟩, decide (j ≠ 6),21,26,25⟩,
⟨⟨F3482.row,F3482.src,rfl,FocusApplied13.a3482⟩, decide (j ≠ 6),21,26,25⟩⟩ else ⟨⟨⟨F273.row,F273.src,rfl,FocusApplied12.a273⟩, decide (j ≠ 10),26,20,24⟩,
⟨⟨F2005.row,F2005.src,rfl,FocusApplied13.a2005⟩, decide (j ≠ 10),26,20,24⟩,
⟨⟨F3119.row,F3119.src,rfl,FocusApplied13.a3119⟩, decide (j ≠ 10),26,20,24⟩⟩) else (if z < 1130 then ⟨⟨⟨F157.row,F157.src,rfl,FocusApplied12.a157⟩, decide (j ≠ 3),18,19,10⟩,
⟨⟨F2808.row,F2808.src,rfl,FocusApplied13.a2808⟩, decide (j ≠ 5),19,18,10⟩,
⟨⟨F4355.row,F4355.src,rfl,FocusApplied14.a4355⟩, decide (j ≠ 5),19,18,10⟩⟩ else ⟨⟨⟨F1518.row,F1518.src,rfl,FocusApplied13.a1518⟩, decide (j ≠ 8),20,18,16⟩,
⟨⟨F2827.row,F2827.src,rfl,FocusApplied13.a2827⟩, decide (j ≠ 3),18,20,16⟩,
⟨⟨F3207.row,F3207.src,rfl,FocusApplied13.a3207⟩, decide (j ≠ 8),20,18,16⟩⟩))) else (if z < 1274 then (if z < 1187 then ⟨⟨⟨F550.row,F550.src,rfl,FocusApplied12.a550⟩, decide (j ≠ 10),24,19,22⟩,
⟨⟨F2831.row,F2831.src,rfl,FocusApplied13.a2831⟩, decide (j ≠ 5),19,24,22⟩,
⟨⟨F4419.row,F4419.src,rfl,FocusApplied14.a4419⟩, decide (j ≠ 10),24,19,22⟩⟩ else (if z < 1272 then ⟨⟨⟨F125.row,F125.src,rfl,FocusApplied12.a125⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨F2891.row,F2891.src,rfl,FocusApplied13.a2891⟩, decide (j ≠ 10),24,20,26⟩,
⟨⟨F3208.row,F3208.src,rfl,FocusApplied13.a3208⟩, decide (j ≠ 8),20,24,26⟩⟩ else ⟨⟨⟨F847.row,F847.src,rfl,FocusApplied12.a847⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨F1939.row,F1939.src,rfl,FocusApplied13.a1939⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨F4091.row,F4091.src,rfl,FocusApplied13.a4091⟩, decide (j ≠ 5),22,23,14⟩⟩)) else (if z < 1284 then (if z < 1283 then ⟨⟨⟨F1474.row,F1474.src,rfl,FocusApplied13.a1474⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨F1893.row,F1893.src,rfl,FocusApplied13.a1893⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨F4159.row,F4159.src,rfl,FocusApplied14.a4159⟩, decide (j ≠ 5),22,24,19⟩⟩ else ⟨⟨⟨F1195.row,F1195.src,rfl,FocusApplied13.a1195⟩, decide (j ≠ 6),25,23,15⟩,
⟨⟨F2903.row,F2903.src,rfl,FocusApplied13.a2903⟩, decide (j ≠ 7),23,25,15⟩,
⟨⟨F4309.row,F4309.src,rfl,FocusApplied14.a4309⟩, decide (j ≠ 6),25,23,15⟩⟩) else (if z < 1307 then ⟨⟨⟨F927.row,F927.src,rfl,FocusApplied12.a927⟩, decide (j ≠ 6),25,26,21⟩,
⟨⟨F2911.row,F2911.src,rfl,FocusApplied13.a2911⟩, decide (j ≠ 8),26,25,21⟩,
⟨⟨F3664.row,F3664.src,rfl,FocusApplied13.a3664⟩, decide (j ≠ 8),26,25,21⟩⟩ else ⟨⟨⟨F92.row,F92.src,rfl,FocusApplied12.a92⟩, decide (j ≠ 9),24,26,20⟩,
⟨⟨F2866.row,F2866.src,rfl,FocusApplied13.a2866⟩, decide (j ≠ 9),24,26,20⟩,
⟨⟨F4260.row,F4260.src,rfl,FocusApplied14.a4260⟩, decide (j ≠ 8),26,24,20⟩⟩))))))
theorem good3 : validChart g3 chart3 = true := by decide +kernel
theorem at3 : attached g3 := by
  exact ⟨batch0,List.mem_of_getElem? (i:=0) rfl, List.mem_of_getElem? (i:=3) rfl⟩
theorem paid3 {p : Points} (hp : physical p Face725)
    (hd : Supports p (Input725.source 3).domain)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (lowPay chart3 p) (highPay chart3 p) (crossPay chart3 p) l u nu :=
  Route725.charge at3 hp hd good3 hl hu hn
end Thomson.Graph18.Joined.Concrete725
#print axioms Thomson.Graph18.Joined.Concrete725.paid3
