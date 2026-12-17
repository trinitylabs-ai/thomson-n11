import SideRailLift
import SideArcData19
import SideElCheck19
import SideJetCap
namespace Thomson.PackedShell.Weight.E19
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 19000
set_option Elab.async false
def ctr7 : Rail.Vec := ![-537845486672,-393181730313,-532864105354,391591254509]
def slope7 : Rail.Vec := ![729095723510,573692636735,717809111932,-573090698551]
#time theorem fit7 : Rail.feasible (pick 19) ctr7 slope7 (1079280178533) 491162 502332 := by decide +kernel
#time theorem speed7 : Rail.ready (pick 19) ctr7 := by decide +kernel
#time theorem front7 : Rail.enough (pick 19) ctr7 3 6 491162 := by decide +kernel
#time theorem back7 : Rail.enough (pick 19) ctr7 1 2 502332 := by decide +kernel
theorem price7 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 19) A7.source (fun i => u i * Stencil.radius) =
      Rail.affine slope7 (1079280178533) u := by
  have b0 : slope7 0 = (729095723510 : ℤ) := by decide
  have b1 : slope7 1 = (573692636735 : ℤ) := by decide
  have b2 : slope7 2 = (717809111932 : ℤ) := by decide
  have b3 : slope7 3 = (-573090698551 : ℤ) := by decide
  norm_num [Stencil.Q,A7.source,A7.source0,A7.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr13 : Rail.Vec := ![-649847130414,376063642385,-775786680344,-530933297132]
def slope13 : Rail.Vec := ![845025497042,-530994700693,1081506654830,795120350383]
#time theorem fit13 : Rail.feasible (pick 19) ctr13 slope13 (1485963173820) 287409 604248 := by decide +kernel
#time theorem speed13 : Rail.ready (pick 19) ctr13 := by decide +kernel
#time theorem front13 : Rail.enough (pick 19) ctr13 3 7 287409 := by decide +kernel
#time theorem back13 : Rail.enough (pick 19) ctr13 2 9 604248 := by decide +kernel
theorem price13 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 19) A13.source (fun i => u i * Stencil.radius) =
      Rail.affine slope13 (1485963173820) u := by
  have b0 : slope13 0 = (845025497042 : ℤ) := by decide
  have b1 : slope13 1 = (-530994700693 : ℤ) := by decide
  have b2 : slope13 2 = (1081506654830 : ℤ) := by decide
  have b3 : slope13 3 = (795120350383 : ℤ) := by decide
  norm_num [Stencil.Q,A13.source,A13.source0,A13.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def envelope (u : Fin 4 → ℝ) : Prop := domain u ∧ 0 ≤ Rail.affine slope7 (1079280178533) u ∧ 0 ≤ Rail.affine slope13 (1485963173820) u
theorem arcNonneg7 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 19) A7.source (fun i => u i * Stencil.radius) := by
  rw [price7]
  exact hu.2.1
theorem arcNonneg13 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 19) A13.source (fun i => u i * Stencil.radius) := by
  rw [price13]
  exact hu.2.2
theorem arcScope (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 37/50)
    (hv : lengthSq v = 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Stencil.Horizon.H 24830280)^2) :
    envelope (fun i => project (pick 19) (fun j => r*v j) i / Stencil.Horizon.H 24830280) := by
  have hr1 : r ≤ 1 := hu.trans (by norm_num)
  have ht : (1+2/10^12)*r^2 ≤ Rail.rH^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans
      (by norm_num [Rail.rH])
  refine ⟨EllMetric.divided (valid_pick 19) compared _ (by unfold Stencil.Horizon.H; positivity) hs, ?_ , ?_ ⟩
  · exact Rail.envelope (i:=3) (j:=6) (k:=1) (l:=2) (valid_pick 19) fit7 speed7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front7 back7 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=7) (k:=2) (l:=9) (valid_pick 19) fit13 speed13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front13 back13 r v hr hr1 hv hc ht
end
end Thomson.PackedShell.Weight.E19
#print axioms Thomson.PackedShell.Weight.E19.arcScope
#print axioms Thomson.PackedShell.Weight.E19.arcNonneg7
#print axioms Thomson.PackedShell.Weight.E19.arcNonneg13
