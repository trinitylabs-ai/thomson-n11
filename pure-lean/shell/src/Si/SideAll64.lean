import SideBroad13
import SideExtB38425051
import SideLateO00
import SideLateO01
import SideLateO031420
import SideLateO043438
import SideLateO051516
import SideLateO06
import SideLateO07
import SideLateO08
import SideLateO10
import SideLateO12
import SideLateO13
import SideLateO17
import SideLateO19
import SideLateO21
import SideLateO2233
import SideLateO25
import SideLateO26
import SideLateO28
import SideLateO29
import SideLateO30
import SideLateO35
import SideLateO36
import SideLateO37
import SideLateO41
import SideLateO43
import SideLateO45
import SideLateO464250
import SideLateO48
import SideLateO49
import SideLateO52
import SideLateO53
import SideLateO54
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePool64 : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCover64 : SideCovers (16/25) latePool64 := (sideInsert O54.pair_bound
  (sideInsert O53.pair_bound
  (sideInsert O52.pair_bound
  (sideInsert (narrowSide (a:=16/25) (b:=69/100) (by norm_num) J51.pair_bound)
  (sideInsert O50.pair_bound
  (sideInsert O49.pair_bound
  (sideInsert O48.pair_bound
  (sideInsert O46.pair_bound
  (sideInsert O45.pair_bound
  (sideInsert O43.pair_bound
  (sideInsert O42.pair_bound
  (sideInsert O41.pair_bound
  (sideInsert O38.pair_bound
  (sideInsert O37.pair_bound
  (sideInsert O36.pair_bound
  (sideInsert O35.pair_bound
  (sideInsert O34.pair_bound
  (sideInsert O33.pair_bound
  (sideInsert O30.pair_bound
  (sideInsert O29.pair_bound
  (sideInsert O28.pair_bound
  (sideInsert O26.pair_bound
  (sideInsert O25.pair_bound
  (sideInsert O22.pair_bound
  (sideInsert O21.pair_bound
  (sideInsert O20.pair_bound
  (sideInsert O19.pair_bound
  (sideInsert O17.pair_bound
  (sideInsert O16.pair_bound
  (sideInsert O15.pair_bound
  (sideInsert O14.pair_bound
  (sideInsert O13.pair_bound
  (sideInsert O12.pair_bound
  (sideInsert O10.pair_bound
  (sideInsert O08.pair_bound
  (sideInsert O07.pair_bound
  (sideInsert O06.pair_bound
  (sideInsert O05.pair_bound
  (sideInsert O04.pair_bound
  (sideInsert O03.pair_bound
  (sideInsert O01.pair_bound
  (sideInsert O00.pair_bound
  (shrinkSides (a:=16/25) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indices64 : ∀ n : Fin 55, n ∈ latePool64 := by decide +kernel
theorem allSide64 : ∀ n, SideOne (16/25) n := fun n => lateCover64 n (indices64 n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide64
