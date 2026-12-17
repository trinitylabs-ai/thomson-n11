import SideRailLift
import SideArcData53
import SideElCheck53
import SideJetCap
namespace Thomson.PackedShell.Weight.E53
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 19000
set_option Elab.async false
def ctr5 : Rail.Vec := ![-651374968409,939706606,-648864436117,939706479]
def slope5 : Rail.Vec := ![880877655191,-1551781791,876202598551,-1550649758]
#time theorem fit5 : Rail.feasible (pick 53) ctr5 slope5 (1170104902142) 671779 694460 := by decide +kernel
#time theorem speed5 : Rail.ready (pick 53) ctr5 := by decide +kernel
#time theorem front5 : Rail.enough (pick 53) ctr5 4 8 671779 := by decide +kernel
#time theorem back5 : Rail.enough (pick 53) ctr5 2 10 694460 := by decide +kernel
theorem price5 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A5.source (fun i => u i * Stencil.radius) =
      Rail.affine slope5 (1170104902142) u := by
  have b0 : slope5 0 = (880877655191 : ℤ) := by decide
  have b1 : slope5 1 = (-1551781791 : ℤ) := by decide
  have b2 : slope5 2 = (876202598551 : ℤ) := by decide
  have b3 : slope5 3 = (-1550649758 : ℤ) := by decide
  norm_num [Stencil.Q,A5.source,A5.source0,A5.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr7 : Rail.Vec := ![-626898639576,3594103636,-729636630616,243574154202]
def slope7 : Rail.Vec := ![819706407118,-27987668181,1013449339787,-383120963946]
#time theorem fit7 : Rail.feasible (pick 53) ctr7 slope7 (1256543177403) 562745 691619 := by decide +kernel
#time theorem speed7 : Rail.ready (pick 53) ctr7 := by decide +kernel
#time theorem front7 : Rail.enough (pick 53) ctr7 3 10 562745 := by decide +kernel
#time theorem back7 : Rail.enough (pick 53) ctr7 4 8 691619 := by decide +kernel
theorem price7 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A7.source (fun i => u i * Stencil.radius) =
      Rail.affine slope7 (1256543177403) u := by
  have b0 : slope7 0 = (819706407118 : ℤ) := by decide
  have b1 : slope7 1 = (-27987668181 : ℤ) := by decide
  have b2 : slope7 2 = (1013449339787 : ℤ) := by decide
  have b3 : slope7 3 = (-383120963946 : ℤ) := by decide
  norm_num [Stencil.Q,A7.source,A7.source0,A7.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr13 : Rail.Vec := ![-722873398654,277054317284,-745005401013,-233976200240]
def slope13 : Rail.Vec := ![971425663141,-412902307347,1012194310845,342078091139]
#time theorem fit13 : Rail.feasible (pick 53) ctr13 slope13 (1265468472259) 397735 448615 := by decide +kernel
#time theorem speed13 : Rail.ready (pick 53) ctr13 := by decide +kernel
#time theorem front13 : Rail.enough (pick 53) ctr13 4 8 397735 := by decide +kernel
#time theorem back13 : Rail.enough (pick 53) ctr13 2 10 448615 := by decide +kernel
theorem price13 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A13.source (fun i => u i * Stencil.radius) =
      Rail.affine slope13 (1265468472259) u := by
  have b0 : slope13 0 = (971425663141 : ℤ) := by decide
  have b1 : slope13 1 = (-412902307347 : ℤ) := by decide
  have b2 : slope13 2 = (1012194310845 : ℤ) := by decide
  have b3 : slope13 3 = (342078091139 : ℤ) := by decide
  norm_num [Stencil.Q,A13.source,A13.source0,A13.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr15 : Rail.Vec := ![-651117480381,-1704,-649124813801,-1671]
def slope15 : Rail.Vec := ![880402126425,4677858,876682032258,7878127]
#time theorem fit15 : Rail.feasible (pick 53) ctr15 slope15 (1170130760046) 672724 693534 := by decide +kernel
#time theorem speed15 : Rail.ready (pick 53) ctr15 := by decide +kernel
#time theorem front15 : Rail.enough (pick 53) ctr15 4 8 672724 := by decide +kernel
#time theorem back15 : Rail.enough (pick 53) ctr15 2 10 693534 := by decide +kernel
theorem price15 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A15.source (fun i => u i * Stencil.radius) =
      Rail.affine slope15 (1170130760046) u := by
  have b0 : slope15 0 = (880402126425 : ℤ) := by decide
  have b1 : slope15 1 = (4677858 : ℤ) := by decide
  have b2 : slope15 2 = (876682032258 : ℤ) := by decide
  have b3 : slope15 3 = (7878127 : ℤ) := by decide
  norm_num [Stencil.Q,A15.source,A15.source0,A15.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr23 : Rail.Vec := ![-699094091354,-286116726279,-659635659166,245556218716]
def slope23 : Rail.Vec := ![954593739922,426090713286,881527520902,-359366336639]
#time theorem fit23 : Rail.feasible (pick 53) ctr23 slope23 (1355848422062) 634773 704984 := by decide +kernel
#time theorem speed23 : Rail.ready (pick 53) ctr23 := by decide +kernel
#time theorem front23 : Rail.enough (pick 53) ctr23 3 10 634773 := by decide +kernel
#time theorem back23 : Rail.enough (pick 53) ctr23 0 8 704984 := by decide +kernel
theorem price23 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A23.source (fun i => u i * Stencil.radius) =
      Rail.affine slope23 (1355848422062) u := by
  have b0 : slope23 0 = (954593739922 : ℤ) := by decide
  have b1 : slope23 1 = (426090713286 : ℤ) := by decide
  have b2 : slope23 2 = (881527520902 : ℤ) := by decide
  have b3 : slope23 3 = (-359366336639 : ℤ) := by decide
  norm_num [Stencil.Q,A23.source,A23.source0,A23.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr39 : Rail.Vec := ![-650696990050,-11687728,-649543194839,1986006667]
def slope39 : Rail.Vec := ![879609838307,-159299995,877471469980,-3112223205]
#time theorem fit39 : Rail.feasible (pick 53) ctr39 slope39 (1170562102607) 672966 694842 := by decide +kernel
#time theorem speed39 : Rail.ready (pick 53) ctr39 := by decide +kernel
#time theorem front39 : Rail.enough (pick 53) ctr39 4 8 672966 := by decide +kernel
#time theorem back39 : Rail.enough (pick 53) ctr39 2 10 694842 := by decide +kernel
theorem price39 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 53) A39.source (fun i => u i * Stencil.radius) =
      Rail.affine slope39 (1170562102607) u := by
  have b0 : slope39 0 = (879609838307 : ℤ) := by decide
  have b1 : slope39 1 = (-159299995 : ℤ) := by decide
  have b2 : slope39 2 = (877471469980 : ℤ) := by decide
  have b3 : slope39 3 = (-3112223205 : ℤ) := by decide
  norm_num [Stencil.Q,A39.source,A39.source0,A39.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def envelope (u : Fin 4 → ℝ) : Prop := domain u ∧ 0 ≤ Rail.affine slope5 (1170104902142) u ∧ 0 ≤ Rail.affine slope7 (1256543177403) u ∧ 0 ≤ Rail.affine slope13 (1265468472259) u ∧ 0 ≤ Rail.affine slope15 (1170130760046) u ∧ 0 ≤ Rail.affine slope23 (1355848422062) u ∧ 0 ≤ Rail.affine slope39 (1170562102607) u
theorem arcNonneg5 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A5.source (fun i => u i * Stencil.radius) := by
  rw [price5]
  exact hu.2.1
theorem arcNonneg7 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A7.source (fun i => u i * Stencil.radius) := by
  rw [price7]
  exact hu.2.2.1
theorem arcNonneg13 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A13.source (fun i => u i * Stencil.radius) := by
  rw [price13]
  exact hu.2.2.2.1
theorem arcNonneg15 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A15.source (fun i => u i * Stencil.radius) := by
  rw [price15]
  exact hu.2.2.2.2.1
theorem arcNonneg23 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A23.source (fun i => u i * Stencil.radius) := by
  rw [price23]
  exact hu.2.2.2.2.2.1
theorem arcNonneg39 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 53) A39.source (fun i => u i * Stencil.radius) := by
  rw [price39]
  exact hu.2.2.2.2.2.2
theorem arcScope (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 37/50)
    (hv : lengthSq v = 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Stencil.Horizon.H 24830280)^2) :
    envelope (fun i => project (pick 53) (fun j => r*v j) i / Stencil.Horizon.H 24830280) := by
  have hr1 : r ≤ 1 := hu.trans (by norm_num)
  have ht : (1+2/10^12)*r^2 ≤ Rail.rH^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans
      (by norm_num [Rail.rH])
  refine ⟨EllMetric.divided (valid_pick 53) compared _ (by unfold Stencil.Horizon.H; positivity) hs, ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact Rail.envelope (i:=4) (j:=8) (k:=2) (l:=10) (valid_pick 53) fit5 speed5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front5 back5 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=10) (k:=4) (l:=8) (valid_pick 53) fit7 speed7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front7 back7 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=4) (j:=8) (k:=2) (l:=10) (valid_pick 53) fit13 speed13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front13 back13 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=4) (j:=8) (k:=2) (l:=10) (valid_pick 53) fit15 speed15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front15 back15 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=10) (k:=0) (l:=8) (valid_pick 53) fit23 speed23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front23 back23 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=4) (j:=8) (k:=2) (l:=10) (valid_pick 53) fit39 speed39
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front39 back39 r v hr hr1 hv hc ht
end
end Thomson.PackedShell.Weight.E53
#print axioms Thomson.PackedShell.Weight.E53.arcScope
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg5
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg7
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg13
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg15
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg23
#print axioms Thomson.PackedShell.Weight.E53.arcNonneg39
