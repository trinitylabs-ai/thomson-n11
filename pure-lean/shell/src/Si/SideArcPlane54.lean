import SideRailLift
import SideArcData54
import SideElCheck54
import SidePrefixMetric
namespace Thomson.PackedShell.Weight.E54
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 19000
set_option Elab.async false
def ctr5 : Rail.Vec := ![-649784312272,277561711,-650459704861,277561765]
def slope5 : Rail.Vec := ![877914549010,-458505927,879171937985,-458277925]
#time theorem fit5 : Rail.feasible (pick 54) ctr5 slope5 (1170093976250) 673653 692405 := by decide +kernel
#time theorem speed5 : Rail.ready (pick 54) ctr5 := by decide +kernel
#time theorem front5 : Rail.enough (pick 54) ctr5 1 9 673653 := by decide +kernel
#time theorem back5 : Rail.enough (pick 54) ctr5 6 10 692405 := by decide +kernel
theorem price5 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A5.source (fun i => u i * Stencil.radius) =
      Rail.affine slope5 (1170093976250) u := by
  have b0 : slope5 0 = (877914549010 : ℤ) := by decide
  have b1 : slope5 1 = (-458505927 : ℤ) := by decide
  have b2 : slope5 2 = (879171937985 : ℤ) := by decide
  have b3 : slope5 3 = (-458277925 : ℤ) := by decide
  norm_num [Stencil.Q,A5.source,A5.source0,A5.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr7 : Rail.Vec := ![-721451473009,-273723641491,-745884343813,234860997188]
def slope7 : Rail.Vec := ![968922357314,407608797201,1013963856081,-343760451045]
#time theorem fit7 : Rail.feasible (pick 54) ctr7 slope7 (1264862014996) 401357 447148 := by decide +kernel
#time theorem speed7 : Rail.ready (pick 54) ctr7 := by decide +kernel
#time theorem front7 : Rail.enough (pick 54) ctr7 1 9 401357 := by decide +kernel
#time theorem back7 : Rail.enough (pick 54) ctr7 6 10 447148 := by decide +kernel
theorem price7 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A7.source (fun i => u i * Stencil.radius) =
      Rail.affine slope7 (1264862014996) u := by
  have b0 : slope7 0 = (968922357314 : ℤ) := by decide
  have b1 : slope7 1 = (407608797201 : ℤ) := by decide
  have b2 : slope7 2 = (1013963856081 : ℤ) := by decide
  have b3 : slope7 3 = (-343760451045 : ℤ) := by decide
  norm_num [Stencil.Q,A7.source,A7.source0,A7.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr13 : Rail.Vec := ![-627829443995,-5188197257,-728700814189,-243088493289]
def slope13 : Rail.Vec := ![821443590245,30436855495,1011705383677,382495881867]
#time theorem fit13 : Rail.feasible (pick 54) ctr13 slope13 (1256105817924) 563960 689702 := by decide +kernel
#time theorem speed13 : Rail.ready (pick 54) ctr13 := by decide +kernel
#time theorem front13 : Rail.enough (pick 54) ctr13 3 10 563960 := by decide +kernel
#time theorem back13 : Rail.enough (pick 54) ctr13 1 9 689702 := by decide +kernel
theorem price13 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A13.source (fun i => u i * Stencil.radius) =
      Rail.affine slope13 (1256105817924) u := by
  have b0 : slope13 0 = (821443590245 : ℤ) := by decide
  have b1 : slope13 1 = (30436855495 : ℤ) := by decide
  have b2 : slope13 2 = (1011705383677 : ℤ) := by decide
  have b3 : slope13 3 = (382495881867 : ℤ) := by decide
  norm_num [Stencil.Q,A13.source,A13.source0,A13.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr15 : Rail.Vec := ![-649662921400,0,-650581034410,0]
def slope15 : Rail.Vec := ![877686192954,2154004,879400211171,3628537]
#time theorem fit15 : Rail.feasible (pick 54) ctr15 slope15 (1170080398643) 673477 692544 := by decide +kernel
#time theorem speed15 : Rail.ready (pick 54) ctr15 := by decide +kernel
#time theorem front15 : Rail.enough (pick 54) ctr15 1 9 673477 := by decide +kernel
#time theorem back15 : Rail.enough (pick 54) ctr15 6 10 692544 := by decide +kernel
theorem price15 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A15.source (fun i => u i * Stencil.radius) =
      Rail.affine slope15 (1170080398643) u := by
  have b0 : slope15 0 = (877686192954 : ℤ) := by decide
  have b1 : slope15 1 = (2154004 : ℤ) := by decide
  have b2 : slope15 2 = (879400211171 : ℤ) := by decide
  have b3 : slope15 3 = (3628537 : ℤ) := by decide
  norm_num [Stencil.Q,A15.source,A15.source0,A15.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr23 : Rail.Vec := ![-649874763197,-131870609,-650369350997,410131848]
def slope23 : Rail.Vec := ![878082949498,170539941,879003668661,-629940685]
#time theorem fit23 : Rail.feasible (pick 54) ctr23 slope23 (1169938847930) 673209 692319 := by decide +kernel
#time theorem speed23 : Rail.ready (pick 54) ctr23 := by decide +kernel
#time theorem front23 : Rail.enough (pick 54) ctr23 1 9 673209 := by decide +kernel
#time theorem back23 : Rail.enough (pick 54) ctr23 6 10 692319 := by decide +kernel
theorem price23 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A23.source (fun i => u i * Stencil.radius) =
      Rail.affine slope23 (1169938847930) u := by
  have b0 : slope23 0 = (878082949498 : ℤ) := by decide
  have b1 : slope23 1 = (170539941 : ℤ) := by decide
  have b2 : slope23 2 = (879003668661 : ℤ) := by decide
  have b3 : slope23 3 = (-629940685 : ℤ) := by decide
  norm_num [Stencil.Q,A23.source,A23.source0,A23.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr29 : Rail.Vec := ![-808032408052,219704068940,-595829295789,79062426109]
def slope29 : Rail.Vec := ![1147463304029,-351913067550,749647082118,-144907301730]
#time theorem fit29 : Rail.feasible (pick 54) ctr29 slope29 (1337753961991) 595453 681802 := by decide +kernel
#time theorem speed29 : Rail.ready (pick 54) ctr29 := by decide +kernel
#time theorem front29 : Rail.enough (pick 54) ctr29 0 9 595453 := by decide +kernel
#time theorem back29 : Rail.enough (pick 54) ctr29 6 10 681802 := by decide +kernel
theorem price29 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A29.source (fun i => u i * Stencil.radius) =
      Rail.affine slope29 (1337753961991) u := by
  have b0 : slope29 0 = (1147463304029 : ℤ) := by decide
  have b1 : slope29 1 = (-351913067550 : ℤ) := by decide
  have b2 : slope29 2 = (749647082118 : ℤ) := by decide
  have b3 : slope29 3 = (-144907301730 : ℤ) := by decide
  norm_num [Stencil.Q,A29.source,A29.source0,A29.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr39 : Rail.Vec := ![-798000821850,-465946876574,-834071827536,408808743820]
def slope39 : Rail.Vec := ![1069603945327,693021727032,1135899606501,-599343204847]
#time theorem fit39 : Rail.feasible (pick 54) ctr39 slope39 (1458093068007) 200723 259725 := by decide +kernel
#time theorem speed39 : Rail.ready (pick 54) ctr39 := by decide +kernel
#time theorem front39 : Rail.enough (pick 54) ctr39 1 9 200723 := by decide +kernel
#time theorem back39 : Rail.enough (pick 54) ctr39 6 10 259725 := by decide +kernel
theorem price39 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A39.source (fun i => u i * Stencil.radius) =
      Rail.affine slope39 (1458093068007) u := by
  have b0 : slope39 0 = (1069603945327 : ℤ) := by decide
  have b1 : slope39 1 = (693021727032 : ℤ) := by decide
  have b2 : slope39 2 = (1135899606501 : ℤ) := by decide
  have b3 : slope39 3 = (-599343204847 : ℤ) := by decide
  norm_num [Stencil.Q,A39.source,A39.source0,A39.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr45 : Rail.Vec := ![-707564907890,285308739088,-653525371377,-245554020594]
def slope45 : Rail.Vec := ![969797480912,-424859147684,869513683583,359378616111]
#time theorem fit45 : Rail.feasible (pick 54) ctr45 slope45 (1358482618849) 641450 695330 := by decide +kernel
#time theorem speed45 : Rail.ready (pick 54) ctr45 := by decide +kernel
#time theorem front45 : Rail.enough (pick 54) ctr45 3 10 641450 := by decide +kernel
#time theorem back45 : Rail.enough (pick 54) ctr45 0 9 695330 := by decide +kernel
theorem price45 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A45.source (fun i => u i * Stencil.radius) =
      Rail.affine slope45 (1358482618849) u := by
  have b0 : slope45 0 = (969797480912 : ℤ) := by decide
  have b1 : slope45 1 = (-424859147684 : ℤ) := by decide
  have b2 : slope45 2 = (869513683583 : ℤ) := by decide
  have b3 : slope45 3 = (359378616111 : ℤ) := by decide
  norm_num [Stencil.Q,A45.source,A45.source0,A45.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr61 : Rail.Vec := ![-649809326413,280885059,-650434799605,-5721560]
def slope61 : Rail.Vec := ![877960107866,-438109414,879126526270,-14048680]
#time theorem fit61 : Rail.feasible (pick 54) ctr61 slope61 (1170143953575) 673619 692622 := by decide +kernel
#time theorem speed61 : Rail.ready (pick 54) ctr61 := by decide +kernel
#time theorem front61 : Rail.enough (pick 54) ctr61 1 9 673619 := by decide +kernel
#time theorem back61 : Rail.enough (pick 54) ctr61 6 10 692622 := by decide +kernel
theorem price61 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 54) A61.source (fun i => u i * Stencil.radius) =
      Rail.affine slope61 (1170143953575) u := by
  have b0 : slope61 0 = (877960107866 : ℤ) := by decide
  have b1 : slope61 1 = (-438109414 : ℤ) := by decide
  have b2 : slope61 2 = (879126526270 : ℤ) := by decide
  have b3 : slope61 3 = (-14048680 : ℤ) := by decide
  norm_num [Stencil.Q,A61.source,A61.source0,A61.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def envelope (u : Fin 4 → ℝ) : Prop := domain u ∧ 0 ≤ Rail.affine slope5 (1170093976250) u ∧ 0 ≤ Rail.affine slope7 (1264862014996) u ∧ 0 ≤ Rail.affine slope13 (1256105817924) u ∧ 0 ≤ Rail.affine slope15 (1170080398643) u ∧ 0 ≤ Rail.affine slope23 (1169938847930) u ∧ 0 ≤ Rail.affine slope29 (1337753961991) u ∧ 0 ≤ Rail.affine slope39 (1458093068007) u ∧ 0 ≤ Rail.affine slope45 (1358482618849) u ∧ 0 ≤ Rail.affine slope61 (1170143953575) u
theorem arcNonneg5 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A5.source (fun i => u i * Stencil.radius) := by
  rw [price5]
  exact hu.2.1
theorem arcNonneg7 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A7.source (fun i => u i * Stencil.radius) := by
  rw [price7]
  exact hu.2.2.1
theorem arcNonneg13 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A13.source (fun i => u i * Stencil.radius) := by
  rw [price13]
  exact hu.2.2.2.1
theorem arcNonneg15 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A15.source (fun i => u i * Stencil.radius) := by
  rw [price15]
  exact hu.2.2.2.2.1
theorem arcNonneg23 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A23.source (fun i => u i * Stencil.radius) := by
  rw [price23]
  exact hu.2.2.2.2.2.1
theorem arcNonneg29 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A29.source (fun i => u i * Stencil.radius) := by
  rw [price29]
  exact hu.2.2.2.2.2.2.1
theorem arcNonneg39 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A39.source (fun i => u i * Stencil.radius) := by
  rw [price39]
  exact hu.2.2.2.2.2.2.2.1
theorem arcNonneg45 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A45.source (fun i => u i * Stencil.radius) := by
  rw [price45]
  exact hu.2.2.2.2.2.2.2.2.1
theorem arcNonneg61 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 54) A61.source (fun i => u i * Stencil.radius) := by
  rw [price61]
  exact hu.2.2.2.2.2.2.2.2.2
theorem arcScope (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 36577/50000)
    (hv : lengthSq v = 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Stencil.Horizon.H 24830280)^2) :
    envelope (fun i => project (pick 54) (fun j => r*v j) i / Stencil.Horizon.H 24830280) := by
  have hr1 : r ≤ 1 := hu.trans (by norm_num)
  have ht : (1+2/10^12)*r^2 ≤ Rail.rH^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans
      (by norm_num [Rail.rH])
  refine ⟨Stencil.prefix_form compared hr hu hv, ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit5 speed5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front5 back5 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit7 speed7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front7 back7 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=10) (k:=1) (l:=9) (valid_pick 54) fit13 speed13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front13 back13 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit15 speed15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front15 back15 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit23 speed23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front23 back23 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=0) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit29 speed29
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front29 back29 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit39 speed39
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front39 back39 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=10) (k:=0) (l:=9) (valid_pick 54) fit45 speed45
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front45 back45 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=1) (j:=9) (k:=6) (l:=10) (valid_pick 54) fit61 speed61
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front61 back61 r v hr hr1 hv hc ht
end
end Thomson.PackedShell.Weight.E54
#print axioms Thomson.PackedShell.Weight.E54.arcScope
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg5
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg7
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg13
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg15
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg23
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg29
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg39
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg45
#print axioms Thomson.PackedShell.Weight.E54.arcNonneg61
