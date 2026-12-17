import SidePrefixWide
import SideBroad13
import SideLateS01
import SideLateS03
import SideLateS04
import SideLateS05
import SideLateS06
import SideLateS07
import SideLateS08
import SideLateS10
import SideLateS12
import SideLateS13
import SideLateS1433
import SideLateS17
import SideLateS19
import SideLateS201534
import SideLateS21
import SideLateS22
import SideLateS25
import SideLateS26
import SideLateS29
import SideLateS30
import SideLateS35
import SideLateS36
import SideLateS37
import SideLateS3816
import SideLateS41
import SideLateS42
import SideLateS43
import SideLateS45
import SideLateS46
import SideLateS48
import SideLateS49
import SideLateS50
import SideLateS51
import SideLateS52
import SideLateS53
import SideLateT00
import SideLateT54
import SideLateU28
namespace Thomson.PackedShell.Weight.E54
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 13000000
theorem arcWide (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 14631/20000)
    (hv : lengthSq v = 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Stencil.Horizon.H 24830280)^2) :
    envelope (fun i => project (pick 54) (fun j => r*v j) i / Stencil.Horizon.H 24830280) := by
  have hr1 : r ≤ 1 := hu.trans (by norm_num)
  have ht : (1+2/10^12)*r^2 ≤ Rail.rH^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans
      (by norm_num [Rail.rH])
  refine ⟨Stencil.prefix_wide_form compared hr hu hv, ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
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
namespace Thomson.PackedShell.T00
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
set_option maxHeartbeats 5000000
theorem wide_bound : SideOne (14631/20000) 0 :=
  sideOnGuard (F:=(Stencil.Near.region (pick 0) Weight.E00.matrix)) (n:=0) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price (Stencil.Near.wideScope Weight.E00.compared) all_signs
end Thomson.PackedShell.T00
#print axioms Thomson.PackedShell.T00.wide_bound
namespace Thomson.PackedShell.T54
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
set_option maxHeartbeats 5000000
theorem wide_bound : SideOne (14631/20000) 54 :=
  sideOnGuard (F:=Weight.E54.envelope) (n:=54) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price Weight.E54.arcWide all_signs
end Thomson.PackedShell.T54
#print axioms Thomson.PackedShell.T54.wide_bound
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePoolPrefix : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCoverPrefix : SideCovers (14631/20000) latePoolPrefix := (sideInsert T54.wide_bound
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S53.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S52.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S51.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S50.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S49.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S48.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S46.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S45.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S43.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S42.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S41.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S38.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S37.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S36.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S35.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S34.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S33.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S30.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S29.pair_bound)
  (sideInsert S28.pair_bound
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S26.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S25.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S22.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S21.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S20.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S19.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S17.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S16.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S15.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S14.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S13.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S12.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S10.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S08.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S07.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S06.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S05.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S04.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S03.pair_bound)
  (sideInsert (narrowSide (a:=14631/20000) (b:=37/50) (by norm_num) S01.pair_bound)
  (sideInsert T00.wide_bound
  (shrinkSides (a:=14631/20000) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indicesPrefix : ∀ n : Fin 55, n ∈ latePoolPrefix := by decide +kernel
theorem allSidePrefix : ∀ n, SideOne (14631/20000) n := fun n => lateCoverPrefix n (indicesPrefix n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSidePrefix
