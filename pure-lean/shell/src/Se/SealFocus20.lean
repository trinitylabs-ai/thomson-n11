import SealFocus19
import CurveReal725
import CvSet1527
import CvSet1542
namespace FocusApplied20
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a1527 : Wide.Checked F1527.row F1527.src := Wide.fromGoal (Curve725.sound F1527.verified)
theorem a1542 : Wide.Checked F1542.row F1542.src := Wide.fromGoal (Curve725.sound F1542.verified)
theorem all : (Wide.Checked F1527.row F1527.src ∧ Wide.Checked F1542.row F1542.src) :=
  (And.intro a1527 a1542)
end FocusApplied20
#print axioms FocusApplied20.all
namespace UnsplitG725
theorem all4623 : statement all4621 ∧ statement FocusApplied20.all :=
  ⟨all4621, FocusApplied20.all⟩
end UnsplitG725
#print axioms UnsplitG725.all4623
namespace Thomson.Graph18.Joined.Concrete725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725
set_option maxHeartbeats 26000000
set_option maxRecDepth 27000
set_option Elab.async false
def chart12 : Route725.Chart := toChart fun z j =>
(if z < 634 then (if z < 315 then (if z < 148 then (if z < 37 then (if z < 14 then ⟨⟨⟨F601.row,F601.src,rfl,FocusApplied16.a601⟩, decide (j ≠ 1),0,1,2⟩,
⟨⟨F2948.row,F2948.src,rfl,FocusApplied17.a2948⟩, decide (j ≠ 1),0,1,2⟩,
⟨⟨F4460.row,F4460.src,rfl,FocusApplied19.a4460⟩, decide (j ≠ 1),0,1,2⟩⟩ else (if z < 26 then ⟨⟨⟨F1351.row,F1351.src,rfl,FocusApplied17.a1351⟩, decide (j ≠ 1),0,3,4⟩,
⟨⟨F3047.row,F3047.src,rfl,FocusApplied17.a3047⟩, decide (j ≠ 1),0,3,4⟩,
⟨⟨F4383.row,F4383.src,rfl,FocusApplied19.a4383⟩, decide (j ≠ 1),0,3,4⟩⟩ else ⟨⟨⟨F180.row,F180.src,rfl,FocusApplied16.a180⟩, decide (j ≠ 2),1,5,6⟩,
⟨⟨F2780.row,F2780.src,rfl,FocusApplied17.a2780⟩, decide (j ≠ 4),5,1,6⟩,
⟨⟨F3263.row,F3263.src,rfl,FocusApplied17.a3263⟩, decide (j ≠ 4),5,1,6⟩⟩)) else (if z < 123 then ⟨⟨⟨F574.row,F574.src,rfl,FocusApplied16.a574⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨F2908.row,F2908.src,rfl,FocusApplied17.a2908⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨F4234.row,F4234.src,rfl,FocusApplied19.a4234⟩, decide (j ≠ 4),5,3,7⟩⟩ else (if z < 124 then ⟨⟨⟨F1451.row,F1451.src,rfl,FocusApplied17.a1451⟩, decide (j ≠ 2),2,0,1⟩,
⟨⟨F2220.row,F2220.src,rfl,FocusApplied17.a2220⟩, decide (j ≠ 0),0,2,1⟩,
⟨⟨F3797.row,F3797.src,rfl,FocusApplied18.a3797⟩, decide (j ≠ 2),2,0,1⟩⟩ else ⟨⟨⟨F1049.row,F1049.src,rfl,FocusApplied16.a1049⟩, decide (j ≠ 3),4,0,3⟩,
⟨⟨F2466.row,F2466.src,rfl,FocusApplied17.a2466⟩, decide (j ≠ 3),4,0,3⟩,
⟨⟨F3992.row,F3992.src,rfl,FocusApplied19.a3992⟩, decide (j ≠ 3),4,0,3⟩⟩))) else (if z < 246 then (if z < 159 then ⟨⟨⟨F715.row,F715.src,rfl,FocusApplied16.a715⟩, decide (j ≠ 5),8,2,9⟩,
⟨⟨F1776.row,F1776.src,rfl,FocusApplied17.a1776⟩, decide (j ≠ 5),8,2,9⟩,
⟨⟨F3300.row,F3300.src,rfl,FocusApplied17.a3300⟩, decide (j ≠ 5),8,2,9⟩⟩ else (if z < 243 then ⟨⟨⟨F427.row,F427.src,rfl,FocusApplied16.a427⟩, decide (j ≠ 3),4,8,10⟩,
⟨⟨F2679.row,F2679.src,rfl,FocusApplied17.a2679⟩, decide (j ≠ 5),8,4,10⟩,
⟨⟨F4108.row,F4108.src,rfl,FocusApplied19.a4108⟩, decide (j ≠ 5),8,4,10⟩⟩ else ⟨⟨⟨F252.row,F252.src,rfl,FocusApplied16.a252⟩, decide (j ≠ 1),2,1,0⟩,
⟨⟨F1542.row,F1542.src,rfl,FocusApplied20.a1542⟩, decide (j ≠ 0),1,2,0⟩,
⟨⟨F4593.row,F4593.src,rfl,FocusApplied19.a4593⟩, decide (j ≠ 1),2,1,0⟩⟩)) else (if z < 292 then (if z < 258 then ⟨⟨⟨F179.row,F179.src,rfl,FocusApplied16.a179⟩, decide (j ≠ 0),1,6,5⟩,
⟨⟨F1707.row,F1707.src,rfl,FocusApplied17.a1707⟩, decide (j ≠ 0),1,6,5⟩,
⟨⟨F4319.row,F4319.src,rfl,FocusApplied19.a4319⟩, decide (j ≠ 4),6,1,5⟩⟩ else ⟨⟨⟨F251.row,F251.src,rfl,FocusApplied16.a251⟩, decide (j ≠ 5),9,2,8⟩,
⟨⟨F2225.row,F2225.src,rfl,FocusApplied17.a2225⟩, decide (j ≠ 5),9,2,8⟩,
⟨⟨F3095.row,F3095.src,rfl,FocusApplied17.a3095⟩, decide (j ≠ 1),2,9,8⟩⟩) else (if z < 304 then ⟨⟨⟨F780.row,F780.src,rfl,FocusApplied16.a780⟩, decide (j ≠ 6),11,6,12⟩,
⟨⟨F2599.row,F2599.src,rfl,FocusApplied17.a2599⟩, decide (j ≠ 4),6,11,12⟩,
⟨⟨F3838.row,F3838.src,rfl,FocusApplied19.a3838⟩, decide (j ≠ 4),6,11,12⟩⟩ else ⟨⟨⟨F1173.row,F1173.src,rfl,FocusApplied17.a1173⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨F1974.row,F1974.src,rfl,FocusApplied17.a1974⟩, decide (j ≠ 5),9,13,14⟩,
⟨⟨F3582.row,F3582.src,rfl,FocusApplied17.a3582⟩, decide (j ≠ 7),13,9,14⟩⟩)))) else (if z < 486 then (if z < 379 then (if z < 364 then ⟨⟨⟨F1086.row,F1086.src,rfl,FocusApplied16.a1086⟩, decide (j ≠ 7),13,11,15⟩,
⟨⟨F2072.row,F2072.src,rfl,FocusApplied17.a2072⟩, decide (j ≠ 7),13,11,15⟩,
⟨⟨F4344.row,F4344.src,rfl,FocusApplied19.a4344⟩, decide (j ≠ 7),13,11,15⟩⟩ else (if z < 367 then ⟨⟨⟨F949.row,F949.src,rfl,FocusApplied16.a949⟩, decide (j ≠ 0),3,4,0⟩,
⟨⟨F2037.row,F2037.src,rfl,FocusApplied17.a2037⟩, decide (j ≠ 0),3,4,0⟩,
⟨⟨F3465.row,F3465.src,rfl,FocusApplied17.a3465⟩, decide (j ≠ 0),3,4,0⟩⟩ else ⟨⟨⟨F512.row,F512.src,rfl,FocusApplied16.a512⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨F2079.row,F2079.src,rfl,FocusApplied17.a2079⟩, decide (j ≠ 4),7,3,5⟩,
⟨⟨F3578.row,F3578.src,rfl,FocusApplied17.a3578⟩, decide (j ≠ 4),7,3,5⟩⟩)) else (if z < 427 then (if z < 415 then ⟨⟨⟨F1204.row,F1204.src,rfl,FocusApplied17.a1204⟩, decide (j ≠ 1),4,10,8⟩,
⟨⟨F2078.row,F2078.src,rfl,FocusApplied17.a2078⟩, decide (j ≠ 5),10,4,8⟩,
⟨⟨F3668.row,F3668.src,rfl,FocusApplied17.a3668⟩, decide (j ≠ 5),10,4,8⟩⟩ else ⟨⟨⟨F778.row,F778.src,rfl,FocusApplied16.a778⟩, decide (j ≠ 4),7,16,17⟩,
⟨⟨F1770.row,F1770.src,rfl,FocusApplied17.a1770⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨F3373.row,F3373.src,rfl,FocusApplied17.a3373⟩, decide (j ≠ 4),7,16,17⟩⟩) else (if z < 460 then ⟨⟨⟨F982.row,F982.src,rfl,FocusApplied16.a982⟩, decide (j ≠ 5),10,18,19⟩,
⟨⟨F1632.row,F1632.src,rfl,FocusApplied17.a1632⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨F3503.row,F3503.src,rfl,FocusApplied17.a3503⟩, decide (j ≠ 9),18,10,19⟩⟩ else ⟨⟨⟨F1149.row,F1149.src,rfl,FocusApplied16.a1149⟩, decide (j ≠ 8),16,18,20⟩,
⟨⟨F2748.row,F2748.src,rfl,FocusApplied17.a2748⟩, decide (j ≠ 8),16,18,20⟩,
⟨⟨F4311.row,F4311.src,rfl,FocusApplied19.a4311⟩, decide (j ≠ 8),16,18,20⟩⟩))) else (if z < 525 then (if z < 487 then ⟨⟨⟨F1466.row,F1466.src,rfl,FocusApplied17.a1466⟩, decide (j ≠ 0),5,6,1⟩,
⟨⟨F2560.row,F2560.src,rfl,FocusApplied17.a2560⟩, decide (j ≠ 2),6,5,1⟩,
⟨⟨F3799.row,F3799.src,rfl,FocusApplied18.a3799⟩, decide (j ≠ 0),5,6,1⟩⟩ else (if z < 512 then ⟨⟨⟨F279.row,F279.src,rfl,FocusApplied16.a279⟩, decide (j ≠ 3),7,5,3⟩,
⟨⟨F1966.row,F1966.src,rfl,FocusApplied17.a1966⟩, decide (j ≠ 3),7,5,3⟩,
⟨⟨F3115.row,F3115.src,rfl,FocusApplied17.a3115⟩, decide (j ≠ 0),5,7,3⟩⟩ else ⟨⟨⟨F1122.row,F1122.src,rfl,FocusApplied16.a1122⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨F1696.row,F1696.src,rfl,FocusApplied17.a1696⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨F4314.row,F4314.src,rfl,FocusApplied19.a4314⟩, decide (j ≠ 6),12,6,11⟩⟩)) else (if z < 618 then (if z < 558 then ⟨⟨⟨F126.row,F126.src,rfl,FocusApplied16.a126⟩, decide (j ≠ 3),7,17,16⟩,
⟨⟨F1765.row,F1765.src,rfl,FocusApplied17.a1765⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨F3176.row,F3176.src,rfl,FocusApplied17.a3176⟩, decide (j ≠ 3),7,17,16⟩⟩ else ⟨⟨⟨F576.row,F576.src,rfl,FocusApplied16.a576⟩, decide (j ≠ 8),17,12,21⟩,
⟨⟨F2784.row,F2784.src,rfl,FocusApplied17.a2784⟩, decide (j ≠ 6),12,17,21⟩,
⟨⟨F3230.row,F3230.src,rfl,FocusApplied17.a3230⟩, decide (j ≠ 6),12,17,21⟩⟩) else (if z < 619 then ⟨⟨⟨F1422.row,F1422.src,rfl,FocusApplied17.a1422⟩, decide (j ≠ 2),9,8,2⟩,
⟨⟨F2949.row,F2949.src,rfl,FocusApplied17.a2949⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨F3635.row,F3635.src,rfl,FocusApplied17.a3635⟩, decide (j ≠ 2),9,8,2⟩⟩ else ⟨⟨⟨F1031.row,F1031.src,rfl,FocusApplied16.a1031⟩, decide (j ≠ 3),10,8,4⟩,
⟨⟨F2535.row,F2535.src,rfl,FocusApplied17.a2535⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨F3663.row,F3663.src,rfl,FocusApplied17.a3663⟩, decide (j ≠ 1),8,10,4⟩⟩))))) else (if z < 1005 then (if z < 778 then (if z < 714 then (if z < 647 then ⟨⟨⟨F471.row,F471.src,rfl,FocusApplied16.a471⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨F1988.row,F1988.src,rfl,FocusApplied17.a1988⟩, decide (j ≠ 2),9,14,13⟩,
⟨⟨F4310.row,F4310.src,rfl,FocusApplied19.a4310⟩, decide (j ≠ 7),14,9,13⟩⟩ else (if z < 692 then ⟨⟨⟨F104.row,F104.src,rfl,FocusApplied16.a104⟩, decide (j ≠ 3),10,19,18⟩,
⟨⟨F1628.row,F1628.src,rfl,FocusApplied17.a1628⟩, decide (j ≠ 3),10,19,18⟩,
⟨⟨F3440.row,F3440.src,rfl,FocusApplied17.a3440⟩, decide (j ≠ 3),10,19,18⟩⟩ else ⟨⟨⟨F1482.row,F1482.src,rfl,FocusApplied17.a1482⟩, decide (j ≠ 7),14,22,23⟩,
⟨⟨F1635.row,F1635.src,rfl,FocusApplied17.a1635⟩, decide (j ≠ 10),22,14,23⟩,
⟨⟨F3545.row,F3545.src,rfl,FocusApplied17.a3545⟩, decide (j ≠ 10),22,14,23⟩⟩)) else (if z < 752 then ⟨⟨⟨F337.row,F337.src,rfl,FocusApplied16.a337⟩, decide (j ≠ 10),22,19,24⟩,
⟨⟨F1649.row,F1649.src,rfl,FocusApplied17.a1649⟩, decide (j ≠ 10),22,19,24⟩,
⟨⟨F4055.row,F4055.src,rfl,FocusApplied19.a4055⟩, decide (j ≠ 10),22,19,24⟩⟩ else (if z < 755 then ⟨⟨⟨F1223.row,F1223.src,rfl,FocusApplied17.a1223⟩, decide (j ≠ 2),11,12,6⟩,
⟨⟨F1551.row,F1551.src,rfl,FocusApplied17.a1551⟩, decide (j ≠ 4),12,11,6⟩,
⟨⟨F4238.row,F4238.src,rfl,FocusApplied19.a4238⟩, decide (j ≠ 4),12,11,6⟩⟩ else ⟨⟨⟨F281.row,F281.src,rfl,FocusApplied16.a281⟩, decide (j ≠ 7),15,11,13⟩,
⟨⟨F1623.row,F1623.src,rfl,FocusApplied17.a1623⟩, decide (j ≠ 2),11,15,13⟩,
⟨⟨F3881.row,F3881.src,rfl,FocusApplied19.a3881⟩, decide (j ≠ 2),11,15,13⟩⟩))) else (if z < 874 then (if z < 813 then ⟨⟨⟨F1057.row,F1057.src,rfl,FocusApplied16.a1057⟩, decide (j ≠ 8),21,12,17⟩,
⟨⟨F3011.row,F3011.src,rfl,FocusApplied17.a3011⟩, decide (j ≠ 8),21,12,17⟩,
⟨⟨F3422.row,F3422.src,rfl,FocusApplied17.a3422⟩, decide (j ≠ 8),21,12,17⟩⟩ else (if z < 824 then ⟨⟨⟨F764.row,F764.src,rfl,FocusApplied16.a764⟩, decide (j ≠ 7),15,25,23⟩,
⟨⟨F2708.row,F2708.src,rfl,FocusApplied17.a2708⟩, decide (j ≠ 10),25,15,23⟩,
⟨⟨F3849.row,F3849.src,rfl,FocusApplied19.a3849⟩, decide (j ≠ 7),15,25,23⟩⟩ else ⟨⟨⟨F294.row,F294.src,rfl,FocusApplied16.a294⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨F2202.row,F2202.src,rfl,FocusApplied17.a2202⟩, decide (j ≠ 8),21,25,26⟩,
⟨⟨F3124.row,F3124.src,rfl,FocusApplied17.a3124⟩, decide (j ≠ 10),25,21,26⟩⟩)) else (if z < 912 then (if z < 875 then ⟨⟨⟨F1161.row,F1161.src,rfl,FocusApplied17.a1161⟩, decide (j ≠ 5),14,13,9⟩,
⟨⟨F2408.row,F2408.src,rfl,FocusApplied17.a2408⟩, decide (j ≠ 5),14,13,9⟩,
⟨⟨F3534.row,F3534.src,rfl,FocusApplied17.a3534⟩, decide (j ≠ 5),14,13,9⟩⟩ else ⟨⟨⟨F529.row,F529.src,rfl,FocusApplied16.a529⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨F2836.row,F2836.src,rfl,FocusApplied17.a2836⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨F4398.row,F4398.src,rfl,FocusApplied19.a4398⟩, decide (j ≠ 6),15,13,11⟩⟩) else (if z < 923 then ⟨⟨⟨F640.row,F640.src,rfl,FocusApplied16.a640⟩, decide (j ≠ 5),14,23,22⟩,
⟨⟨F2073.row,F2073.src,rfl,FocusApplied17.a2073⟩, decide (j ≠ 10),23,14,22⟩,
⟨⟨F4403.row,F4403.src,rfl,FocusApplied19.a4403⟩, decide (j ≠ 5),14,23,22⟩⟩ else ⟨⟨⟨F1133.row,F1133.src,rfl,FocusApplied16.a1133⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨F2848.row,F2848.src,rfl,FocusApplied17.a2848⟩, decide (j ≠ 10),23,15,25⟩,
⟨⟨F3544.row,F3544.src,rfl,FocusApplied17.a3544⟩, decide (j ≠ 6),15,23,25⟩⟩)))) else (if z < 1154 then (if z < 1044 then (if z < 1010 then ⟨⟨⟨F1507.row,F1507.src,rfl,FocusApplied17.a1507⟩, decide (j ≠ 3),16,17,7⟩,
⟨⟨F2778.row,F2778.src,rfl,FocusApplied17.a2778⟩, decide (j ≠ 4),17,16,7⟩,
⟨⟨F3569.row,F3569.src,rfl,FocusApplied17.a3569⟩, decide (j ≠ 4),17,16,7⟩⟩ else (if z < 1018 then ⟨⟨⟨F43.row,F43.src,rfl,FocusApplied16.a43⟩, decide (j ≠ 3),16,20,18⟩,
⟨⟨F1659.row,F1659.src,rfl,FocusApplied17.a1659⟩, decide (j ≠ 3),16,20,18⟩,
⟨⟨F3348.row,F3348.src,rfl,FocusApplied17.a3348⟩, decide (j ≠ 3),16,20,18⟩⟩ else ⟨⟨⟨F403.row,F403.src,rfl,FocusApplied16.a403⟩, decide (j ≠ 4),17,21,12⟩,
⟨⟨F2503.row,F2503.src,rfl,FocusApplied17.a2503⟩, decide (j ≠ 4),17,21,12⟩,
⟨⟨F4009.row,F4009.src,rfl,FocusApplied19.a4009⟩, decide (j ≠ 4),17,21,12⟩⟩)) else (if z < 1127 then (if z < 1077 then ⟨⟨⟨F864.row,F864.src,rfl,FocusApplied16.a864⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨F2909.row,F2909.src,rfl,FocusApplied17.a2909⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨F3496.row,F3496.src,rfl,FocusApplied17.a3496⟩, decide (j ≠ 6),21,26,25⟩⟩ else ⟨⟨⟨F1465.row,F1465.src,rfl,FocusApplied17.a1465⟩, decide (j ≠ 9),20,26,24⟩,
⟨⟨F2029.row,F2029.src,rfl,FocusApplied17.a2029⟩, decide (j ≠ 10),26,20,24⟩,
⟨⟨F3086.row,F3086.src,rfl,FocusApplied17.a3086⟩, decide (j ≠ 9),20,26,24⟩⟩) else (if z < 1130 then ⟨⟨⟨F539.row,F539.src,rfl,FocusApplied16.a539⟩, decide (j ≠ 3),18,19,10⟩,
⟨⟨F2825.row,F2825.src,rfl,FocusApplied17.a2825⟩, decide (j ≠ 3),18,19,10⟩,
⟨⟨F4323.row,F4323.src,rfl,FocusApplied19.a4323⟩, decide (j ≠ 3),18,19,10⟩⟩ else ⟨⟨⟨F1177.row,F1177.src,rfl,FocusApplied17.a1177⟩, decide (j ≠ 8),20,18,16⟩,
⟨⟨F2795.row,F2795.src,rfl,FocusApplied17.a2795⟩, decide (j ≠ 8),20,18,16⟩,
⟨⟨F3594.row,F3594.src,rfl,FocusApplied17.a3594⟩, decide (j ≠ 8),20,18,16⟩⟩))) else (if z < 1274 then (if z < 1187 then ⟨⟨⟨F1527.row,F1527.src,rfl,FocusApplied20.a1527⟩, decide (j ≠ 5),19,24,22⟩,
⟨⟨F1713.row,F1713.src,rfl,FocusApplied17.a1713⟩, decide (j ≠ 10),24,19,22⟩,
⟨⟨F3609.row,F3609.src,rfl,FocusApplied17.a3609⟩, decide (j ≠ 10),24,19,22⟩⟩ else (if z < 1272 then ⟨⟨⟨F131.row,F131.src,rfl,FocusApplied16.a131⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨F2861.row,F2861.src,rfl,FocusApplied17.a2861⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨F3186.row,F3186.src,rfl,FocusApplied17.a3186⟩, decide (j ≠ 8),20,24,26⟩⟩ else ⟨⟨⟨F1478.row,F1478.src,rfl,FocusApplied17.a1478⟩, decide (j ≠ 5),22,23,14⟩,
⟨⟨F2592.row,F2592.src,rfl,FocusApplied17.a2592⟩, decide (j ≠ 5),22,23,14⟩,
⟨⟨F4103.row,F4103.src,rfl,FocusApplied19.a4103⟩, decide (j ≠ 5),22,23,14⟩⟩)) else (if z < 1284 then (if z < 1283 then ⟨⟨⟨F1475.row,F1475.src,rfl,FocusApplied17.a1475⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨F1957.row,F1957.src,rfl,FocusApplied17.a1957⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨F3396.row,F3396.src,rfl,FocusApplied17.a3396⟩, decide (j ≠ 5),22,24,19⟩⟩ else ⟨⟨⟨F991.row,F991.src,rfl,FocusApplied16.a991⟩, decide (j ≠ 7),23,25,15⟩,
⟨⟨F2855.row,F2855.src,rfl,FocusApplied17.a2855⟩, decide (j ≠ 6),25,23,15⟩,
⟨⟨F3571.row,F3571.src,rfl,FocusApplied17.a3571⟩, decide (j ≠ 7),23,25,15⟩⟩) else (if z < 1307 then ⟨⟨⟨F1093.row,F1093.src,rfl,FocusApplied16.a1093⟩, decide (j ≠ 8),26,25,21⟩,
⟨⟨F2112.row,F2112.src,rfl,FocusApplied17.a2112⟩, decide (j ≠ 8),26,25,21⟩,
⟨⟨F4178.row,F4178.src,rfl,FocusApplied19.a4178⟩, decide (j ≠ 8),26,25,21⟩⟩ else ⟨⟨⟨F1074.row,F1074.src,rfl,FocusApplied16.a1074⟩, decide (j ≠ 8),26,24,20⟩,
⟨⟨F2852.row,F2852.src,rfl,FocusApplied17.a2852⟩, decide (j ≠ 8),26,24,20⟩,
⟨⟨F4399.row,F4399.src,rfl,FocusApplied19.a4399⟩, decide (j ≠ 8),26,24,20⟩⟩))))))
theorem good12 : validChart g12 chart12 = true := by decide +kernel
theorem at12 : attached g12 := by
  exact ⟨batch1,List.mem_of_getElem? (i:=1) rfl, List.mem_of_getElem? (i:=4) rfl⟩
theorem paid12 {p : Points} (hp : physical p Face725)
    (hd : Supports p (Input725.source 12).domain)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (lowPay chart12 p) (highPay chart12 p) (crossPay chart12 p) l u nu :=
  Route725.charge at12 hp hd good12 hl hu hn
end Thomson.Graph18.Joined.Concrete725
#print axioms Thomson.Graph18.Joined.Concrete725.paid12
