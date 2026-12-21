import SealFocus4
import CurveReal725
import CvSet0616
import CvSet2050
namespace FocusApplied5
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
set_option Elab.async false
theorem a616 : Wide.Checked F616.row F616.src := Wide.fromGoal (Curve725.sound F616.verified)
theorem a2050 : Wide.Checked F2050.row F2050.src := Wide.fromGoal (Curve725.sound F2050.verified)
theorem all : (Wide.Checked F616.row F616.src ∧ Wide.Checked F2050.row F2050.src) :=
  (And.intro a616 a2050)
end FocusApplied5
#print axioms FocusApplied5.all
namespace UnsplitG725
theorem all3789 : statement all3787 ∧ statement FocusApplied5.all :=
  ⟨all3787, FocusApplied5.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3789
namespace Thomson.Graph18.Joined.Concrete725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725
set_option maxHeartbeats 26000000
set_option maxRecDepth 27000
set_option Elab.async false
def chart6 : Route725.Chart := toChart fun z j =>
(if z < 634 then (if z < 315 then (if z < 148 then (if z < 37 then (if z < 14 then ⟨⟨⟨F661.row,F661.src,rfl,FlexG725.a661⟩, decide (j ≠ 1),0,1,2⟩,
⟨⟨W2233.row,W2233.src,rfl,ofFull Wide.Sealed.a2233⟩, decide (j ≠ 2),1,0,2⟩,
⟨⟨W3280.row,W3280.src,rfl,ofFull Wide.Sealed.a3280⟩, decide (j ≠ 2),1,0,2⟩⟩ else (if z < 26 then ⟨⟨⟨F112.row,F112.src,rfl,FlexG725.a112⟩, decide (j ≠ 3),3,0,4⟩,
⟨⟨F2063.row,F2063.src,rfl,FlexG725.a2063⟩, decide (j ≠ 1),0,3,4⟩,
⟨⟨F4271.row,F4271.src,rfl,FlexG725.a4271⟩, decide (j ≠ 3),3,0,4⟩⟩ else ⟨⟨⟨W717.row,W717.src,rfl,ofFull Wide.Sealed.a717⟩, decide (j ≠ 4),5,1,6⟩,
⟨⟨F1792.row,F1792.src,rfl,FlexG725.a1792⟩, decide (j ≠ 4),5,1,6⟩,
⟨⟨W3746.row,W3746.src,rfl,ofFull Wide.Sealed.a3746⟩, decide (j ≠ 4),5,1,6⟩⟩)) else (if z < 123 then ⟨⟨⟨F8.row,F8.src,rfl,FlexG725.a8⟩, decide (j ≠ 4),5,3,7⟩,
⟨⟨F3075.row,F3075.src,rfl,FlexG725.a3075⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨F4441.row,F4441.src,rfl,FlexG725.a4441⟩, decide (j ≠ 3),3,5,7⟩⟩ else (if z < 124 then ⟨⟨⟨W1436.row,W1436.src,rfl,Wide.Sealed.a1436⟩, decide (j ≠ 0),0,2,1⟩,
⟨⟨F2159.row,F2159.src,rfl,FlexG725.a2159⟩, decide (j ≠ 2),2,0,1⟩,
⟨⟨W3644.row,W3644.src,rfl,ofFull Wide.Sealed.a3644⟩, decide (j ≠ 0),0,2,1⟩⟩ else ⟨⟨⟨F901.row,F901.src,rfl,FlexG725.a901⟩, decide (j ≠ 0),0,4,3⟩,
⟨⟨F2437.row,F2437.src,rfl,FlexG725.a2437⟩, decide (j ≠ 0),0,4,3⟩,
⟨⟨W3859.row,W3859.src,rfl,ofFull Wide.Sealed.a3859⟩, decide (j ≠ 0),0,4,3⟩⟩))) else (if z < 246 then (if z < 159 then ⟨⟨⟨W191.row,W191.src,rfl,ofFull Wide.Sealed.a191⟩, decide (j ≠ 5),8,2,9⟩,
⟨⟨F2204.row,F2204.src,rfl,FlexG725.a2204⟩, decide (j ≠ 2),2,8,9⟩,
⟨⟨W4484.row,W4484.src,rfl,ofFull Wide.Sealed.a4484⟩, decide (j ≠ 5),8,2,9⟩⟩ else (if z < 243 then ⟨⟨⟨W414.row,W414.src,rfl,ofFull Wide.Sealed.a414⟩, decide (j ≠ 5),8,4,10⟩,
⟨⟨W2378.row,W2378.src,rfl,ofFull Wide.Sealed.a2378⟩, decide (j ≠ 5),8,4,10⟩,
⟨⟨W3948.row,W3948.src,rfl,ofFull Wide.Sealed.a3948⟩, decide (j ≠ 5),8,4,10⟩⟩ else ⟨⟨⟨F1421.row,F1421.src,rfl,FlexG725.a1421⟩, decide (j ≠ 1),2,1,0⟩,
⟨⟨W2207.row,W2207.src,rfl,Wide.Sealed.a2207⟩, decide (j ≠ 0),1,2,0⟩,
⟨⟨W4607.row,W4607.src,rfl,ofFull Wide.Sealed.a4607⟩, decide (j ≠ 1),2,1,0⟩⟩)) else (if z < 292 then (if z < 258 then ⟨⟨⟨W24.row,W24.src,rfl,ofFull Wide.Sealed.a24⟩, decide (j ≠ 4),6,1,5⟩,
⟨⟨F1797.row,F1797.src,rfl,FlexG725.a1797⟩, decide (j ≠ 4),6,1,5⟩,
⟨⟨W3792.row,W3792.src,rfl,ofFull Wide.Sealed.a3792⟩, decide (j ≠ 4),6,1,5⟩⟩ else ⟨⟨⟨F662.row,F662.src,rfl,FlexG725.a662⟩, decide (j ≠ 1),2,9,8⟩,
⟨⟨W2259.row,W2259.src,rfl,ofFull Wide.Sealed.a2259⟩, decide (j ≠ 1),2,9,8⟩,
⟨⟨W4608.row,W4608.src,rfl,ofFull Wide.Sealed.a4608⟩, decide (j ≠ 5),9,2,8⟩⟩) else (if z < 304 then ⟨⟨⟨W274.row,W274.src,rfl,ofFull Wide.Sealed.a274⟩, decide (j ≠ 6),11,6,12⟩,
⟨⟨W2479.row,W2479.src,rfl,ofFull Wide.Sealed.a2479⟩, decide (j ≠ 4),6,11,12⟩,
⟨⟨W3103.row,W3103.src,rfl,ofFull Wide.Sealed.a3103⟩, decide (j ≠ 6),11,6,12⟩⟩ else ⟨⟨⟨F747.row,F747.src,rfl,FlexG725.a747⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨W2993.row,W2993.src,rfl,ofFull Wide.Sealed.a2993⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨W3757.row,W3757.src,rfl,Wide.Sealed.a3757⟩, decide (j ≠ 5),9,13,14⟩⟩)))) else (if z < 486 then (if z < 379 then (if z < 364 then ⟨⟨⟨W2.row,W2.src,rfl,ofFull Wide.Sealed.a2⟩, decide (j ≠ 6),11,13,15⟩,
⟨⟨F2516.row,F2516.src,rfl,FlexG725.a2516⟩, decide (j ≠ 7),13,11,15⟩,
⟨⟨W3102.row,W3102.src,rfl,ofFull Wide.Sealed.a3102⟩, decide (j ≠ 6),11,13,15⟩⟩ else (if z < 367 then ⟨⟨⟨F1051.row,F1051.src,rfl,FlexG725.a1051⟩, decide (j ≠ 0),3,4,0⟩,
⟨⟨F2368.row,F2368.src,rfl,FlexG725.a2368⟩, decide (j ≠ 0),3,4,0⟩,
⟨⟨W3390.row,W3390.src,rfl,ofFull Wide.Sealed.a3390⟩, decide (j ≠ 0),3,4,0⟩⟩ else ⟨⟨⟨F614.row,F614.src,rfl,FlexG725.a614⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨F1806.row,F1806.src,rfl,FlexG725.a1806⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨W3802.row,W3802.src,rfl,Wide.Sealed.a3802⟩, decide (j ≠ 0),3,7,5⟩⟩)) else (if z < 427 then (if z < 415 then ⟨⟨⟨W1227.row,W1227.src,rfl,ofFull Wide.Sealed.a1227⟩, decide (j ≠ 5),10,4,8⟩,
⟨⟨W2351.row,W2351.src,rfl,ofFull Wide.Sealed.a2351⟩, decide (j ≠ 5),10,4,8⟩,
⟨⟨W4094.row,W4094.src,rfl,ofFull Wide.Sealed.a4094⟩, decide (j ≠ 5),10,4,8⟩⟩ else ⟨⟨⟨F678.row,F678.src,rfl,FlexG725.a678⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨W2241.row,W2241.src,rfl,ofFull Wide.Sealed.a2241⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨W3084.row,W3084.src,rfl,Wide.Sealed.a3084⟩, decide (j ≠ 8),16,7,17⟩⟩) else (if z < 460 then ⟨⟨⟨F862.row,F862.src,rfl,FlexG725.a862⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨W1861.row,W1861.src,rfl,ofFull Wide.Sealed.a1861⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨W3341.row,W3341.src,rfl,Wide.Sealed.a3341⟩, decide (j ≠ 9),18,10,19⟩⟩ else ⟨⟨⟨W807.row,W807.src,rfl,ofFull Wide.Sealed.a807⟩, decide (j ≠ 8),16,18,20⟩,
⟨⟨W2010.row,W2010.src,rfl,ofFull Wide.Sealed.a2010⟩, decide (j ≠ 9),18,16,20⟩,
⟨⟨W3338.row,W3338.src,rfl,ofFull Wide.Sealed.a3338⟩, decide (j ≠ 8),16,18,20⟩⟩))) else (if z < 525 then (if z < 487 then ⟨⟨⟨F1409.row,F1409.src,rfl,FlexG725.a1409⟩, decide (j ≠ 0),5,6,1⟩,
⟨⟨W2946.row,W2946.src,rfl,ofFull Wide.Sealed.a2946⟩, decide (j ≠ 2),6,5,1⟩,
⟨⟨F4452.row,F4452.src,rfl,FlexG725.a4452⟩, decide (j ≠ 0),5,6,1⟩⟩ else (if z < 512 then ⟨⟨⟨F732.row,F732.src,rfl,FlexG725.a732⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨F1572.row,F1572.src,rfl,FlexG725.a1572⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨W3750.row,W3750.src,rfl,Wide.Sealed.a3750⟩, decide (j ≠ 0),5,7,3⟩⟩ else ⟨⟨⟨W1490.row,W1490.src,rfl,ofFull Wide.Sealed.a1490⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨W1830.row,W1830.src,rfl,ofFull Wide.Sealed.a1830⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨W3343.row,W3343.src,rfl,ofFull Wide.Sealed.a3343⟩, decide (j ≠ 6),12,6,11⟩⟩)) else (if z < 618 then (if z < 558 then ⟨⟨⟨F676.row,F676.src,rfl,FlexG725.a676⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨W2234.row,W2234.src,rfl,ofFull Wide.Sealed.a2234⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨W4621.row,W4621.src,rfl,Wide.Sealed.a4621⟩, decide (j ≠ 8),17,7,16⟩⟩ else ⟨⟨⟨W282.row,W282.src,rfl,ofFull Wide.Sealed.a282⟩, decide (j ≠ 8),17,12,21⟩,
⟨⟨W2764.row,W2764.src,rfl,ofFull Wide.Sealed.a2764⟩, decide (j ≠ 8),17,12,21⟩,
⟨⟨W3808.row,W3808.src,rfl,ofFull Wide.Sealed.a3808⟩, decide (j ≠ 6),12,17,21⟩⟩) else (if z < 619 then ⟨⟨⟨F232.row,F232.src,rfl,FlexG725.a232⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨W2264.row,W2264.src,rfl,ofFull Wide.Sealed.a2264⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨W3700.row,W3700.src,rfl,ofFull Wide.Sealed.a3700⟩, decide (j ≠ 2),9,8,2⟩⟩ else ⟨⟨⟨W1240.row,W1240.src,rfl,ofFull Wide.Sealed.a1240⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨W2594.row,W2594.src,rfl,ofFull Wide.Sealed.a2594⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨W4273.row,W4273.src,rfl,Wide.Sealed.a4273⟩, decide (j ≠ 3),10,8,4⟩⟩))))) else (if z < 1005 then (if z < 778 then (if z < 714 then (if z < 647 then ⟨⟨⟨F21.row,F21.src,rfl,FlexG725.a21⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨W2743.row,W2743.src,rfl,ofFull Wide.Sealed.a2743⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨W4622.row,W4622.src,rfl,Wide.Sealed.a4622⟩, decide (j ≠ 2),9,14,13⟩⟩ else (if z < 692 then ⟨⟨⟨F744.row,F744.src,rfl,FlexG725.a744⟩, decide (j ≠ 9),19,10,18⟩,
⟨⟨W2556.row,W2556.src,rfl,ofFull Wide.Sealed.a2556⟩, decide (j ≠ 9),19,10,18⟩,
⟨⟨W3097.row,W3097.src,rfl,ofFull Wide.Sealed.a3097⟩, decide (j ≠ 9),19,10,18⟩⟩ else ⟨⟨⟨F700.row,F700.src,rfl,FlexG725.a700⟩, decide (j ≠ 7),14,22,23⟩,
⟨⟨W3029.row,W3029.src,rfl,ofFull Wide.Sealed.a3029⟩, decide (j ≠ 10),22,14,23⟩,
⟨⟨W3702.row,W3702.src,rfl,Wide.Sealed.a3702⟩, decide (j ≠ 10),22,14,23⟩⟩)) else (if z < 752 then ⟨⟨⟨F256.row,F256.src,rfl,FlexG725.a256⟩, decide (j ≠ 9),19,22,24⟩,
⟨⟨W2307.row,W2307.src,rfl,ofFull Wide.Sealed.a2307⟩, decide (j ≠ 9),19,22,24⟩,
⟨⟨W3744.row,W3744.src,rfl,Wide.Sealed.a3744⟩, decide (j ≠ 10),22,19,24⟩⟩ else (if z < 755 then ⟨⟨⟨W203.row,W203.src,rfl,ofFull Wide.Sealed.a203⟩, decide (j ≠ 2),11,12,6⟩,
⟨⟨W2190.row,W2190.src,rfl,ofFull Wide.Sealed.a2190⟩, decide (j ≠ 2),11,12,6⟩,
⟨⟨W3211.row,W3211.src,rfl,ofFull Wide.Sealed.a3211⟩, decide (j ≠ 2),11,12,6⟩⟩ else ⟨⟨⟨F918.row,F918.src,rfl,FlexG725.a918⟩, decide (j ≠ 2),11,15,13⟩,
⟨⟨W1634.row,W1634.src,rfl,ofFull Wide.Sealed.a1634⟩, decide (j ≠ 2),11,15,13⟩,
⟨⟨W3924.row,W3924.src,rfl,ofFull Wide.Sealed.a3924⟩, decide (j ≠ 7),15,11,13⟩⟩))) else (if z < 874 then (if z < 813 then ⟨⟨⟨W357.row,W357.src,rfl,ofFull Wide.Sealed.a357⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨W2341.row,W2341.src,rfl,ofFull Wide.Sealed.a2341⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨W4508.row,W4508.src,rfl,ofFull Wide.Sealed.a4508⟩, decide (j ≠ 4),12,21,17⟩⟩ else (if z < 824 then ⟨⟨⟨F616.row,F616.src,rfl,FocusApplied5.a616⟩, decide (j ≠ 7),15,25,23⟩,
⟨⟨F2050.row,F2050.src,rfl,FocusApplied5.a2050⟩, decide (j ≠ 10),25,15,23⟩,
⟨⟨F3883.row,F3883.src,rfl,FocusApplied3.a3883⟩, decide (j ≠ 10),25,15,23⟩⟩ else ⟨⟨⟨F314.row,F314.src,rfl,FlexG725.a314⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨W1943.row,W1943.src,rfl,ofFull Wide.Sealed.a1943⟩, decide (j ≠ 8),21,25,26⟩,
⟨⟨W3861.row,W3861.src,rfl,Wide.Sealed.a3861⟩, decide (j ≠ 10),25,21,26⟩⟩)) else (if z < 912 then (if z < 875 then ⟨⟨⟨W418.row,W418.src,rfl,ofFull Wide.Sealed.a418⟩, decide (j ≠ 5),14,13,9⟩,
⟨⟨F3079.row,F3079.src,rfl,FlexG725.a3079⟩, decide (j ≠ 5),14,13,9⟩,
⟨⟨W3244.row,W3244.src,rfl,ofFull Wide.Sealed.a3244⟩, decide (j ≠ 5),14,13,9⟩⟩ else ⟨⟨⟨F638.row,F638.src,rfl,FlexG725.a638⟩, decide (j ≠ 6),15,13,11⟩,
⟨⟨W3040.row,W3040.src,rfl,ofFull Wide.Sealed.a3040⟩, decide (j ≠ 6),15,13,11⟩,
⟨⟨W3190.row,W3190.src,rfl,ofFull Wide.Sealed.a3190⟩, decide (j ≠ 6),15,13,11⟩⟩) else (if z < 923 then ⟨⟨⟨W1239.row,W1239.src,rfl,ofFull Wide.Sealed.a1239⟩, decide (j ≠ 10),23,14,22⟩,
⟨⟨F2142.row,F2142.src,rfl,FlexG725.a2142⟩, decide (j ≠ 5),14,23,22⟩,
⟨⟨W4443.row,W4443.src,rfl,ofFull Wide.Sealed.a4443⟩, decide (j ≠ 10),23,14,22⟩⟩ else ⟨⟨⟨F1120.row,F1120.src,rfl,FocusApplied4.a1120⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨F2873.row,F2873.src,rfl,FocusApplied3.a2873⟩, decide (j ≠ 10),23,15,25⟩,
⟨⟨F3561.row,F3561.src,rfl,FocusApplied3.a3561⟩, decide (j ≠ 10),23,15,25⟩⟩)))) else (if z < 1154 then (if z < 1044 then (if z < 1010 then ⟨⟨⟨W192.row,W192.src,rfl,ofFull Wide.Sealed.a192⟩, decide (j ≠ 3),16,17,7⟩,
⟨⟨F3081.row,F3081.src,rfl,FlexG725.a3081⟩, decide (j ≠ 4),17,16,7⟩,
⟨⟨W4590.row,W4590.src,rfl,ofFull Wide.Sealed.a4590⟩, decide (j ≠ 3),16,17,7⟩⟩ else (if z < 1018 then ⟨⟨⟨W324.row,W324.src,rfl,ofFull Wide.Sealed.a324⟩, decide (j ≠ 3),16,20,18⟩,
⟨⟨W1764.row,W1764.src,rfl,ofFull Wide.Sealed.a1764⟩, decide (j ≠ 9),20,16,18⟩,
⟨⟨W3875.row,W3875.src,rfl,ofFull Wide.Sealed.a3875⟩, decide (j ≠ 3),16,20,18⟩⟩ else ⟨⟨⟨W810.row,W810.src,rfl,ofFull Wide.Sealed.a810⟩, decide (j ≠ 6),21,17,12⟩,
⟨⟨W1727.row,W1727.src,rfl,ofFull Wide.Sealed.a1727⟩, decide (j ≠ 6),21,17,12⟩,
⟨⟨W3258.row,W3258.src,rfl,ofFull Wide.Sealed.a3258⟩, decide (j ≠ 6),21,17,12⟩⟩)) else (if z < 1127 then (if z < 1077 then ⟨⟨⟨W402.row,W402.src,rfl,ofFull Wide.Sealed.a402⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨F1728.row,F1728.src,rfl,FlexG725.a1728⟩, decide (j ≠ 6),21,26,25⟩,
⟨⟨W4037.row,W4037.src,rfl,ofFull Wide.Sealed.a4037⟩, decide (j ≠ 6),21,26,25⟩⟩ else ⟨⟨⟨W374.row,W374.src,rfl,ofFull Wide.Sealed.a374⟩, decide (j ≠ 9),20,26,24⟩,
⟨⟨W1994.row,W1994.src,rfl,ofFull Wide.Sealed.a1994⟩, decide (j ≠ 10),26,20,24⟩,
⟨⟨W3933.row,W3933.src,rfl,ofFull Wide.Sealed.a3933⟩, decide (j ≠ 10),26,20,24⟩⟩) else (if z < 1130 then ⟨⟨⟨W371.row,W371.src,rfl,ofFull Wide.Sealed.a371⟩, decide (j ≠ 5),19,18,10⟩,
⟨⟨F2936.row,F2936.src,rfl,FlexG725.a2936⟩, decide (j ≠ 5),19,18,10⟩,
⟨⟨W3202.row,W3202.src,rfl,ofFull Wide.Sealed.a3202⟩, decide (j ≠ 5),19,18,10⟩⟩ else ⟨⟨⟨W1002.row,W1002.src,rfl,ofFull Wide.Sealed.a1002⟩, decide (j ≠ 3),18,20,16⟩,
⟨⟨W1834.row,W1834.src,rfl,ofFull Wide.Sealed.a1834⟩, decide (j ≠ 3),18,20,16⟩,
⟨⟨W3690.row,W3690.src,rfl,ofFull Wide.Sealed.a3690⟩, decide (j ≠ 3),18,20,16⟩⟩))) else (if z < 1274 then (if z < 1187 then ⟨⟨⟨W1378.row,W1378.src,rfl,Wide.Sealed.a1378⟩, decide (j ≠ 10),24,19,22⟩,
⟨⟨F2133.row,F2133.src,rfl,FlexG725.a2133⟩, decide (j ≠ 5),19,24,22⟩,
⟨⟨W4433.row,W4433.src,rfl,ofFull Wide.Sealed.a4433⟩, decide (j ≠ 5),19,24,22⟩⟩ else (if z < 1272 then ⟨⟨⟨W106.row,W106.src,rfl,ofFull Wide.Sealed.a106⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨W2414.row,W2414.src,rfl,ofFull Wide.Sealed.a2414⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨W3965.row,W3965.src,rfl,ofFull Wide.Sealed.a3965⟩, decide (j ≠ 8),20,24,26⟩⟩ else ⟨⟨⟨F263.row,F263.src,rfl,FlexG725.a263⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨W2318.row,W2318.src,rfl,ofFull Wide.Sealed.a2318⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨W4498.row,W4498.src,rfl,Wide.Sealed.a4498⟩, decide (j ≠ 5),22,23,14⟩⟩)) else (if z < 1284 then (if z < 1283 then ⟨⟨⟨F757.row,F757.src,rfl,FlexG725.a757⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨F1807.row,F1807.src,rfl,FlexG725.a1807⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨W3795.row,W3795.src,rfl,Wide.Sealed.a3795⟩, decide (j ≠ 5),22,24,19⟩⟩ else ⟨⟨⟨F1129.row,F1129.src,rfl,FocusApplied4.a1129⟩, decide (j ≠ 7),23,25,15⟩,
⟨⟨F1726.row,F1726.src,rfl,FocusApplied4.a1726⟩, decide (j ≠ 7),23,25,15⟩,
⟨⟨F3546.row,F3546.src,rfl,FocusApplied4.a3546⟩, decide (j ≠ 6),25,23,15⟩⟩) else (if z < 1307 then ⟨⟨⟨F361.row,F361.src,rfl,FlexG725.a361⟩, decide (j ≠ 8),26,25,21⟩,
⟨⟨W1919.row,W1919.src,rfl,ofFull Wide.Sealed.a1919⟩, decide (j ≠ 8),26,25,21⟩,
⟨⟨F3884.row,F3884.src,rfl,FlexG725.a3884⟩, decide (j ≠ 8),26,25,21⟩⟩ else ⟨⟨⟨W1001.row,W1001.src,rfl,ofFull Wide.Sealed.a1001⟩, decide (j ≠ 9),24,26,20⟩,
⟨⟨W1914.row,W1914.src,rfl,ofFull Wide.Sealed.a1914⟩, decide (j ≠ 8),26,24,20⟩,
⟨⟨W3936.row,W3936.src,rfl,ofFull Wide.Sealed.a3936⟩, decide (j ≠ 9),24,26,20⟩⟩))))))
theorem good6 : validChart g6 chart6 = true := by decide +kernel
theorem at6 : attached g6 := by
  exact ⟨batch0,List.mem_of_getElem? (i:=0) rfl, List.mem_of_getElem? (i:=6) rfl⟩
theorem paid6 {p : Points} (hp : physical p Face725)
    (hd : Supports p (Input725.source 6).domain)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (lowPay chart6 p) (highPay chart6 p) (crossPay chart6 p) l u nu :=
  Route725.charge at6 hp hd good6 hl hu hn
end Thomson.Graph18.Joined.Concrete725
#print axioms Thomson.Graph18.Joined.Concrete725.paid6
