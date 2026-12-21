import Power725All
import AngleRoute725
namespace Thomson.Graph18.Joined.Concrete725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725
set_option maxHeartbeats 26000000
set_option maxRecDepth 27000
set_option Elab.async false
theorem ofFull {a : Anchor725.A} {s : PFrame.Domain} (h : Wide.Sealed.FullyChecked a s) :
    Wide.Checked a s := fun x y z hx _ => h x y z hx
theorem a537 : Wide.Checked BoxFirst537.row PExact.source := by
  intro x y z hs _
  have hp := PWitness.a537 x y z hs
  have hm : BoxFirst537.row.mode = 0 := rfl
  have he : BoxFirst537.row.fee = 0 := rfl
  simp only [Delta, allowance, hm, he, Int.cast_zero, zero_div, zero_add, Nat.zero_ne_one, if_false]
  exact sub_nonneg.mpr hp
structure Face3 where
  l : Request 0
  h : Request 1
  c : Request 2
def code (i j k : Site) : Nat := 121*i.val + 11*min j.val k.val + max j.val k.val
def toChart (table : Nat → Site → Face3) : Route725.Chart where
  l i f := (table (code i (others f i).1 (others f i).2) (others f i).1).l
  h i f := (table (code i (others f i).1 (others f i).2) (others f i).1).h
  c r := (table (code r.c r.a r.b) r.a).c
  d r := (table (code r.d r.a r.b) r.a).c
def chart9 : Route725.Chart := toChart fun z j =>
(if z < 634 then (if z < 315 then (if z < 148 then (if z < 37 then (if z < 14 then ⟨⟨⟨W815.row,W815.src,rfl,ofFull Wide.Sealed.a815⟩, decide (j ≠ 2),0,1,2⟩,
⟨⟨W1654.row,W1654.src,rfl,ofFull Wide.Sealed.a1654⟩, decide (j ≠ 2),0,1,2⟩,
⟨⟨W4513.row,W4513.src,rfl,ofFull Wide.Sealed.a4513⟩, decide (j ≠ 1),1,0,2⟩⟩ else (if z < 26 then ⟨⟨⟨W312.row,W312.src,rfl,ofFull Wide.Sealed.a312⟩, decide (j ≠ 3),3,1,4⟩,
⟨⟨W1756.row,W1756.src,rfl,ofFull Wide.Sealed.a1756⟩, decide (j ≠ 1),1,3,4⟩,
⟨⟨W3890.row,W3890.src,rfl,ofFull Wide.Sealed.a3890⟩, decide (j ≠ 3),3,1,4⟩⟩ else ⟨⟨⟨W592.row,W592.src,rfl,ofFull Wide.Sealed.a592⟩, decide (j ≠ 2),0,5,6⟩,
⟨⟨W2976.row,W2976.src,rfl,ofFull Wide.Sealed.a2976⟩, decide (j ≠ 4),5,0,6⟩,
⟨⟨W4469.row,W4469.src,rfl,ofFull Wide.Sealed.a4469⟩, decide (j ≠ 4),5,0,6⟩⟩)) else (if z < 123 then ⟨⟨⟨W590.row,W590.src,rfl,ofFull Wide.Sealed.a590⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨W2978.row,W2978.src,rfl,ofFull Wide.Sealed.a2978⟩, decide (j ≠ 3),3,5,7⟩,
⟨⟨W3275.row,W3275.src,rfl,ofFull Wide.Sealed.a3275⟩, decide (j ≠ 3),3,5,7⟩⟩ else (if z < 124 then ⟨⟨⟨W818.row,W818.src,rfl,ofFull Wide.Sealed.a818⟩, decide (j ≠ 0),1,2,0⟩,
⟨⟨W2625.row,W2625.src,rfl,ofFull Wide.Sealed.a2625⟩, decide (j ≠ 2),2,1,0⟩,
⟨⟨W3403.row,W3403.src,rfl,ofFull Wide.Sealed.a3403⟩, decide (j ≠ 0),1,2,0⟩⟩ else ⟨⟨⟨W816.row,W816.src,rfl,ofFull Wide.Sealed.a816⟩, decide (j ≠ 0),1,4,3⟩,
⟨⟨W1760.row,W1760.src,rfl,ofFull Wide.Sealed.a1760⟩, decide (j ≠ 0),1,4,3⟩,
⟨⟨W4532.row,W4532.src,rfl,ofFull Wide.Sealed.a4532⟩, decide (j ≠ 3),4,1,3⟩⟩))) else (if z < 246 then (if z < 159 then ⟨⟨⟨W594.row,W594.src,rfl,ofFull Wide.Sealed.a594⟩, decide (j ≠ 2),2,8,9⟩,
⟨⟨W2154.row,W2154.src,rfl,ofFull Wide.Sealed.a2154⟩, decide (j ≠ 2),2,8,9⟩,
⟨⟨W4474.row,W4474.src,rfl,ofFull Wide.Sealed.a4474⟩, decide (j ≠ 5),8,2,9⟩⟩ else (if z < 243 then ⟨⟨⟨W591.row,W591.src,rfl,ofFull Wide.Sealed.a591⟩, decide (j ≠ 5),8,4,10⟩,
⟨⟨W2981.row,W2981.src,rfl,ofFull Wide.Sealed.a2981⟩, decide (j ≠ 5),8,4,10⟩,
⟨⟨W4476.row,W4476.src,rfl,ofFull Wide.Sealed.a4476⟩, decide (j ≠ 3),4,8,10⟩⟩ else ⟨⟨⟨W339.row,W339.src,rfl,ofFull Wide.Sealed.a339⟩, decide (j ≠ 0),0,2,1⟩,
⟨⟨W2478.row,W2478.src,rfl,ofFull Wide.Sealed.a2478⟩, decide (j ≠ 0),0,2,1⟩,
⟨⟨W3385.row,W3385.src,rfl,ofFull Wide.Sealed.a3385⟩, decide (j ≠ 1),2,0,1⟩⟩)) else (if z < 292 then (if z < 258 then ⟨⟨⟨W702.row,W702.src,rfl,ofFull Wide.Sealed.a702⟩, decide (j ≠ 0),0,6,5⟩,
⟨⟨W1801.row,W1801.src,rfl,ofFull Wide.Sealed.a1801⟩, decide (j ≠ 0),0,6,5⟩,
⟨⟨W3290.row,W3290.src,rfl,ofFull Wide.Sealed.a3290⟩, decide (j ≠ 4),6,0,5⟩⟩ else ⟨⟨⟨W681.row,W681.src,rfl,ofFull Wide.Sealed.a681⟩, decide (j ≠ 1),2,9,8⟩,
⟨⟨W2988.row,W2988.src,rfl,ofFull Wide.Sealed.a2988⟩, decide (j ≠ 1),2,9,8⟩,
⟨⟨W3708.row,W3708.src,rfl,ofFull Wide.Sealed.a3708⟩, decide (j ≠ 5),9,2,8⟩⟩) else (if z < 304 then ⟨⟨⟨W1442.row,W1442.src,rfl,ofFull Wide.Sealed.a1442⟩, decide (j ≠ 6),11,6,12⟩,
⟨⟨W2258.row,W2258.src,rfl,ofFull Wide.Sealed.a2258⟩, decide (j ≠ 6),11,6,12⟩,
⟨⟨W3711.row,W3711.src,rfl,ofFull Wide.Sealed.a3711⟩, decide (j ≠ 4),6,11,12⟩⟩ else ⟨⟨⟨W685.row,W685.src,rfl,ofFull Wide.Sealed.a685⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨W1802.row,W1802.src,rfl,ofFull Wide.Sealed.a1802⟩, decide (j ≠ 7),13,9,14⟩,
⟨⟨W3714.row,W3714.src,rfl,ofFull Wide.Sealed.a3714⟩, decide (j ≠ 5),9,13,14⟩⟩)))) else (if z < 486 then (if z < 379 then (if z < 364 then ⟨⟨⟨W286.row,W286.src,rfl,ofFull Wide.Sealed.a286⟩, decide (j ≠ 6),11,13,15⟩,
⟨⟨W1936.row,W1936.src,rfl,ofFull Wide.Sealed.a1936⟩, decide (j ≠ 6),11,13,15⟩,
⟨⟨W3257.row,W3257.src,rfl,ofFull Wide.Sealed.a3257⟩, decide (j ≠ 6),11,13,15⟩⟩ else (if z < 367 then ⟨⟨⟨W1472.row,W1472.src,rfl,ofFull Wide.Sealed.a1472⟩, decide (j ≠ 1),4,3,1⟩,
⟨⟨W2558.row,W2558.src,rfl,ofFull Wide.Sealed.a2558⟩, decide (j ≠ 0),3,4,1⟩,
⟨⟨W3381.row,W3381.src,rfl,ofFull Wide.Sealed.a3381⟩, decide (j ≠ 1),4,3,1⟩⟩ else ⟨⟨⟨W242.row,W242.src,rfl,ofFull Wide.Sealed.a242⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨W1800.row,W1800.src,rfl,ofFull Wide.Sealed.a1800⟩, decide (j ≠ 0),3,7,5⟩,
⟨⟨W3722.row,W3722.src,rfl,ofFull Wide.Sealed.a3722⟩, decide (j ≠ 0),3,7,5⟩⟩)) else (if z < 427 then (if z < 415 then ⟨⟨⟨W1440.row,W1440.src,rfl,ofFull Wide.Sealed.a1440⟩, decide (j ≠ 1),4,10,8⟩,
⟨⟨W2990.row,W2990.src,rfl,ofFull Wide.Sealed.a2990⟩, decide (j ≠ 1),4,10,8⟩,
⟨⟨W3710.row,W3710.src,rfl,ofFull Wide.Sealed.a3710⟩, decide (j ≠ 5),10,4,8⟩⟩ else ⟨⟨⟨W687.row,W687.src,rfl,ofFull Wide.Sealed.a687⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨W2262.row,W2262.src,rfl,ofFull Wide.Sealed.a2262⟩, decide (j ≠ 8),16,7,17⟩,
⟨⟨W3709.row,W3709.src,rfl,ofFull Wide.Sealed.a3709⟩, decide (j ≠ 4),7,16,17⟩⟩) else (if z < 460 then ⟨⟨⟨W611.row,W611.src,rfl,ofFull Wide.Sealed.a611⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨W1568.row,W1568.src,rfl,ofFull Wide.Sealed.a1568⟩, decide (j ≠ 9),18,10,19⟩,
⟨⟨W4623.row,W4623.src,rfl,ofFull Wide.Sealed.a4623⟩, decide (j ≠ 5),10,18,19⟩⟩ else ⟨⟨⟨W772.row,W772.src,rfl,ofFull Wide.Sealed.a772⟩, decide (j ≠ 9),18,16,20⟩,
⟨⟨W2671.row,W2671.src,rfl,ofFull Wide.Sealed.a2671⟩, decide (j ≠ 9),18,16,20⟩,
⟨⟨W3340.row,W3340.src,rfl,ofFull Wide.Sealed.a3340⟩, decide (j ≠ 9),18,16,20⟩⟩))) else (if z < 525 then (if z < 487 then ⟨⟨⟨W668.row,W668.src,rfl,ofFull Wide.Sealed.a668⟩, decide (j ≠ 0),5,6,0⟩,
⟨⟨W1811.row,W1811.src,rfl,ofFull Wide.Sealed.a1811⟩, decide (j ≠ 0),5,6,0⟩,
⟨⟨W4612.row,W4612.src,rfl,ofFull Wide.Sealed.a4612⟩, decide (j ≠ 2),6,5,0⟩⟩ else (if z < 512 then ⟨⟨⟨W229.row,W229.src,rfl,ofFull Wide.Sealed.a229⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨W1571.row,W1571.src,rfl,ofFull Wide.Sealed.a1571⟩, decide (j ≠ 0),5,7,3⟩,
⟨⟨W4617.row,W4617.src,rfl,ofFull Wide.Sealed.a4617⟩, decide (j ≠ 3),7,5,3⟩⟩ else ⟨⟨⟨W234.row,W234.src,rfl,ofFull Wide.Sealed.a234⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨W2279.row,W2279.src,rfl,ofFull Wide.Sealed.a2279⟩, decide (j ≠ 6),12,6,11⟩,
⟨⟨W3698.row,W3698.src,rfl,ofFull Wide.Sealed.a3698⟩, decide (j ≠ 2),6,12,11⟩⟩)) else (if z < 618 then (if z < 558 then ⟨⟨⟨W671.row,W671.src,rfl,ofFull Wide.Sealed.a671⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨W2296.row,W2296.src,rfl,ofFull Wide.Sealed.a2296⟩, decide (j ≠ 8),17,7,16⟩,
⟨⟨W3697.row,W3697.src,rfl,ofFull Wide.Sealed.a3697⟩, decide (j ≠ 8),17,7,16⟩⟩ else ⟨⟨⟨W649.row,W649.src,rfl,ofFull Wide.Sealed.a649⟩, decide (j ≠ 8),17,12,21⟩,
⟨⟨F2203.row,F2203.src,rfl,FlexG725.a2203⟩, decide (j ≠ 6),12,17,21⟩,
⟨⟨W4591.row,W4591.src,rfl,ofFull Wide.Sealed.a4591⟩, decide (j ≠ 8),17,12,21⟩⟩) else (if z < 619 then ⟨⟨⟨W225.row,W225.src,rfl,ofFull Wide.Sealed.a225⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨W2339.row,W2339.src,rfl,ofFull Wide.Sealed.a2339⟩, decide (j ≠ 1),8,9,2⟩,
⟨⟨W3277.row,W3277.src,rfl,ofFull Wide.Sealed.a3277⟩, decide (j ≠ 2),9,8,2⟩⟩ else ⟨⟨⟨W663.row,W663.src,rfl,ofFull Wide.Sealed.a663⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨W2994.row,W2994.src,rfl,ofFull Wide.Sealed.a2994⟩, decide (j ≠ 1),8,10,4⟩,
⟨⟨W3276.row,W3276.src,rfl,ofFull Wide.Sealed.a3276⟩, decide (j ≠ 3),10,8,4⟩⟩))))) else (if z < 1005 then (if z < 778 then (if z < 714 then (if z < 647 then ⟨⟨⟨W674.row,W674.src,rfl,ofFull Wide.Sealed.a674⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨W2286.row,W2286.src,rfl,ofFull Wide.Sealed.a2286⟩, decide (j ≠ 7),14,9,13⟩,
⟨⟨W4611.row,W4611.src,rfl,ofFull Wide.Sealed.a4611⟩, decide (j ≠ 7),14,9,13⟩⟩ else (if z < 692 then ⟨⟨⟨W1441.row,W1441.src,rfl,ofFull Wide.Sealed.a1441⟩, decide (j ≠ 9),19,10,18⟩,
⟨⟨W2265.row,W2265.src,rfl,ofFull Wide.Sealed.a2265⟩, decide (j ≠ 9),19,10,18⟩,
⟨⟨W3083.row,W3083.src,rfl,ofFull Wide.Sealed.a3083⟩, decide (j ≠ 9),19,10,18⟩⟩ else ⟨⟨⟨W682.row,W682.src,rfl,ofFull Wide.Sealed.a682⟩, decide (j ≠ 7),14,22,23⟩,
⟨⟨W2165.row,W2165.src,rfl,ofFull Wide.Sealed.a2165⟩, decide (j ≠ 7),14,22,23⟩,
⟨⟨W4618.row,W4618.src,rfl,ofFull Wide.Sealed.a4618⟩, decide (j ≠ 7),14,22,23⟩⟩)) else (if z < 752 then ⟨⟨⟨W670.row,W670.src,rfl,ofFull Wide.Sealed.a670⟩, decide (j ≠ 9),19,22,24⟩,
⟨⟨W2301.row,W2301.src,rfl,ofFull Wide.Sealed.a2301⟩, decide (j ≠ 9),19,22,24⟩,
⟨⟨W3279.row,W3279.src,rfl,ofFull Wide.Sealed.a3279⟩, decide (j ≠ 10),22,19,24⟩⟩ else (if z < 755 then ⟨⟨⟨W1397.row,W1397.src,rfl,ofFull Wide.Sealed.a1397⟩, decide (j ≠ 4),12,11,6⟩,
⟨⟨W1747.row,W1747.src,rfl,ofFull Wide.Sealed.a1747⟩, decide (j ≠ 2),11,12,6⟩,
⟨⟨W3637.row,W3637.src,rfl,ofFull Wide.Sealed.a3637⟩, decide (j ≠ 2),11,12,6⟩⟩ else ⟨⟨⟨W290.row,W290.src,rfl,ofFull Wide.Sealed.a290⟩, decide (j ≠ 2),11,15,13⟩,
⟨⟨W2610.row,W2610.src,rfl,ofFull Wide.Sealed.a2610⟩, decide (j ≠ 2),11,15,13⟩,
⟨⟨W3899.row,W3899.src,rfl,ofFull Wide.Sealed.a3899⟩, decide (j ≠ 7),15,11,13⟩⟩))) else (if z < 874 then (if z < 813 then ⟨⟨⟨F664.row,F664.src,rfl,FlexG725.a664⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨W2996.row,W2996.src,rfl,ofFull Wide.Sealed.a2996⟩, decide (j ≠ 4),12,21,17⟩,
⟨⟨W4595.row,W4595.src,rfl,ofFull Wide.Sealed.a4595⟩, decide (j ≠ 4),12,21,17⟩⟩ else (if z < 824 then ⟨⟨⟨W296.row,W296.src,rfl,ofFull Wide.Sealed.a296⟩, decide (j ≠ 10),25,15,23⟩,
⟨⟨W1678.row,W1678.src,rfl,ofFull Wide.Sealed.a1678⟩, decide (j ≠ 7),15,25,23⟩,
⟨⟨W4502.row,W4502.src,rfl,ofFull Wide.Sealed.a4502⟩, decide (j ≠ 7),15,25,23⟩⟩ else ⟨⟨⟨F15.row,F15.src,rfl,FlexG725.a15⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨F2217.row,F2217.src,rfl,FlexG725.a2217⟩, decide (j ≠ 10),25,21,26⟩,
⟨⟨W3286.row,W3286.src,rfl,Wide.Sealed.a3286⟩, decide (j ≠ 8),21,25,26⟩⟩)) else (if z < 912 then (if z < 875 then ⟨⟨⟨W598.row,W598.src,rfl,ofFull Wide.Sealed.a598⟩, decide (j ≠ 5),14,13,9⟩,
⟨⟨W2975.row,W2975.src,rfl,ofFull Wide.Sealed.a2975⟩, decide (j ≠ 2),13,14,9⟩,
⟨⟨W4479.row,W4479.src,rfl,ofFull Wide.Sealed.a4479⟩, decide (j ≠ 2),13,14,9⟩⟩ else ⟨⟨⟨W46.row,W46.src,rfl,ofFull Wide.Sealed.a46⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨W2701.row,W2701.src,rfl,ofFull Wide.Sealed.a2701⟩, decide (j ≠ 2),13,15,11⟩,
⟨⟨W3988.row,W3988.src,rfl,ofFull Wide.Sealed.a3988⟩, decide (j ≠ 6),15,13,11⟩⟩) else (if z < 923 then ⟨⟨⟨W1379.row,W1379.src,rfl,ofFull Wide.Sealed.a1379⟩, decide (j ≠ 5),14,23,22⟩,
⟨⟨W2150.row,W2150.src,rfl,ofFull Wide.Sealed.a2150⟩, decide (j ≠ 10),23,14,22⟩,
⟨⟨W4468.row,W4468.src,rfl,ofFull Wide.Sealed.a4468⟩, decide (j ≠ 5),14,23,22⟩⟩ else ⟨⟨⟨W794.row,W794.src,rfl,ofFull Wide.Sealed.a794⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨W1552.row,W1552.src,rfl,ofFull Wide.Sealed.a1552⟩, decide (j ≠ 6),15,23,25⟩,
⟨⟨W3927.row,W3927.src,rfl,ofFull Wide.Sealed.a3927⟩, decide (j ≠ 10),23,15,25⟩⟩)))) else (if z < 1154 then (if z < 1044 then (if z < 1010 then ⟨⟨⟨W597.row,W597.src,rfl,ofFull Wide.Sealed.a597⟩, decide (j ≠ 4),17,16,7⟩,
⟨⟨W1554.row,W1554.src,rfl,ofFull Wide.Sealed.a1554⟩, decide (j ≠ 4),17,16,7⟩,
⟨⟨W4478.row,W4478.src,rfl,ofFull Wide.Sealed.a4478⟩, decide (j ≠ 3),16,17,7⟩⟩ else (if z < 1018 then ⟨⟨⟨W32.row,W32.src,rfl,ofFull Wide.Sealed.a32⟩, decide (j ≠ 9),20,16,18⟩,
⟨⟨W2619.row,W2619.src,rfl,ofFull Wide.Sealed.a2619⟩, decide (j ≠ 3),16,20,18⟩,
⟨⟨W3895.row,W3895.src,rfl,ofFull Wide.Sealed.a3895⟩, decide (j ≠ 9),20,16,18⟩⟩ else ⟨⟨⟨F12.row,F12.src,rfl,FlexG725.a12⟩, decide (j ≠ 4),17,21,12⟩,
⟨⟨W2195.row,W2195.src,rfl,ofFull Wide.Sealed.a2195⟩, decide (j ≠ 4),17,21,12⟩,
⟨⟨W4594.row,W4594.src,rfl,ofFull Wide.Sealed.a4594⟩, decide (j ≠ 4),17,21,12⟩⟩)) else (if z < 1127 then (if z < 1077 then ⟨⟨⟨F672.row,F672.src,rfl,FlexG725.a672⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨F2219.row,F2219.src,rfl,FlexG725.a2219⟩, decide (j ≠ 10),26,21,25⟩,
⟨⟨W3713.row,W3713.src,rfl,Wide.Sealed.a3713⟩, decide (j ≠ 10),26,21,25⟩⟩ else ⟨⟨⟨W812.row,W812.src,rfl,ofFull Wide.Sealed.a812⟩, decide (j ≠ 9),20,26,24⟩,
⟨⟨W2638.row,W2638.src,rfl,ofFull Wide.Sealed.a2638⟩, decide (j ≠ 10),26,20,24⟩,
⟨⟨W3125.row,W3125.src,rfl,ofFull Wide.Sealed.a3125⟩, decide (j ≠ 9),20,26,24⟩⟩) else (if z < 1130 then ⟨⟨⟨W220.row,W220.src,rfl,ofFull Wide.Sealed.a220⟩, decide (j ≠ 5),19,18,10⟩,
⟨⟨W2965.row,W2965.src,rfl,ofFull Wide.Sealed.a2965⟩, decide (j ≠ 3),18,19,10⟩,
⟨⟨W3248.row,W3248.src,rfl,ofFull Wide.Sealed.a3248⟩, decide (j ≠ 3),18,19,10⟩⟩ else ⟨⟨⟨W1467.row,W1467.src,rfl,ofFull Wide.Sealed.a1467⟩, decide (j ≠ 8),20,18,16⟩,
⟨⟨W2666.row,W2666.src,rfl,ofFull Wide.Sealed.a2666⟩, decide (j ≠ 3),18,20,16⟩,
⟨⟨W3380.row,W3380.src,rfl,ofFull Wide.Sealed.a3380⟩, decide (j ≠ 3),18,20,16⟩⟩))) else (if z < 1274 then (if z < 1187 then ⟨⟨⟨W1368.row,W1368.src,rfl,ofFull Wide.Sealed.a1368⟩, decide (j ≠ 10),24,19,22⟩,
⟨⟨W2972.row,W2972.src,rfl,ofFull Wide.Sealed.a2972⟩, decide (j ≠ 10),24,19,22⟩,
⟨⟨W4472.row,W4472.src,rfl,ofFull Wide.Sealed.a4472⟩, decide (j ≠ 10),24,19,22⟩⟩ else (if z < 1272 then ⟨⟨⟨W790.row,W790.src,rfl,ofFull Wide.Sealed.a790⟩, decide (j ≠ 8),20,24,26⟩,
⟨⟨W2771.row,W2771.src,rfl,ofFull Wide.Sealed.a2771⟩, decide (j ≠ 10),24,20,26⟩,
⟨⟨W3928.row,W3928.src,rfl,ofFull Wide.Sealed.a3928⟩, decide (j ≠ 8),20,24,26⟩⟩ else ⟨⟨⟨W691.row,W691.src,rfl,ofFull Wide.Sealed.a691⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨W2283.row,W2283.src,rfl,ofFull Wide.Sealed.a2283⟩, decide (j ≠ 7),23,22,14⟩,
⟨⟨W3732.row,W3732.src,rfl,ofFull Wide.Sealed.a3732⟩, decide (j ≠ 5),22,23,14⟩⟩)) else (if z < 1284 then (if z < 1283 then ⟨⟨⟨W241.row,W241.src,rfl,ofFull Wide.Sealed.a241⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨W2276.row,W2276.src,rfl,ofFull Wide.Sealed.a2276⟩, decide (j ≠ 9),24,22,19⟩,
⟨⟨W3728.row,W3728.src,rfl,ofFull Wide.Sealed.a3728⟩, decide (j ≠ 9),24,22,19⟩⟩ else ⟨⟨⟨W1470.row,W1470.src,rfl,ofFull Wide.Sealed.a1470⟩, decide (j ≠ 6),25,23,15⟩,
⟨⟨W2587.row,W2587.src,rfl,ofFull Wide.Sealed.a2587⟩, decide (j ≠ 6),25,23,15⟩,
⟨⟨W3885.row,W3885.src,rfl,ofFull Wide.Sealed.a3885⟩, decide (j ≠ 7),23,25,15⟩⟩) else (if z < 1307 then ⟨⟨⟨F607.row,F607.src,rfl,FlexG725.a607⟩, decide (j ≠ 6),25,26,21⟩,
⟨⟨F2974.row,F2974.src,rfl,FlexG725.a2974⟩, decide (j ≠ 6),25,26,21⟩,
⟨⟨F4485.row,F4485.src,rfl,FlexG725.a4485⟩, decide (j ≠ 8),26,25,21⟩⟩ else ⟨⟨⟨W37.row,W37.src,rfl,ofFull Wide.Sealed.a37⟩, decide (j ≠ 8),26,24,20⟩,
⟨⟨W2530.row,W2530.src,rfl,ofFull Wide.Sealed.a2530⟩, decide (j ≠ 8),26,24,20⟩,
⟨⟨W3865.row,W3865.src,rfl,ofFull Wide.Sealed.a3865⟩, decide (j ≠ 8),26,24,20⟩⟩))))))
theorem good9 : validChart g9 chart9 = true := by decide +kernel
theorem at9 : attached g9 := by
  exact ⟨batch1,List.mem_of_getElem? (i:=1) rfl, List.mem_of_getElem? (i:=1) rfl⟩
theorem paid9 {p : Points} (hp : physical p Face725)
    (hd : Supports p (Input725.source 9).domain)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (lowPay chart9 p) (highPay chart9 p) (crossPay chart9 p) l u nu :=
  Route725.charge at9 hp hd good9 hl hu hn
end Thomson.Graph18.Joined.Concrete725
#print axioms Thomson.Graph18.Joined.Concrete725.paid9
