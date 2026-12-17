import SideBroad13
import SideExtB38425051
import SideLateQ00
import SideLateQ01
import SideLateQ03
import SideLateQ04
import SideLateQ05
import SideLateQ07
import SideLateQ10
import SideLateQ151634
import SideLateQ17
import SideLateQ22
import SideLateQ25
import SideLateQ28
import SideLateQ35
import SideLateQ36
import SideLateQ3833
import SideLateQ41
import SideLateQ43
import SideLateQ45
import SideLateQ46
import SideLateQ48
import SideLateQ52
import SideLateQ53
import SideLateQ54
import SideLateR06
import SideLateR08
import SideLateR12
import SideLateR13
import SideLateR1420
import SideLateR19
import SideLateR21
import SideLateR26
import SideLateR29
import SideLateR30
import SideLateR37
import SideLateR49
import SideLateS42
import SideLateS50
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePool67 : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCover67 : SideCovers (67/100) latePool67 := (sideInsert Q54.pair_bound
  (sideInsert Q53.pair_bound
  (sideInsert Q52.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) J51.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=37/50) (by norm_num) S50.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R49.pair_bound)
  (sideInsert Q48.pair_bound
  (sideInsert Q46.pair_bound
  (sideInsert Q45.pair_bound
  (sideInsert Q43.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=37/50) (by norm_num) S42.pair_bound)
  (sideInsert Q41.pair_bound
  (sideInsert Q38.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R37.pair_bound)
  (sideInsert Q36.pair_bound
  (sideInsert Q35.pair_bound
  (sideInsert Q34.pair_bound
  (sideInsert Q33.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R30.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R29.pair_bound)
  (sideInsert Q28.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R26.pair_bound)
  (sideInsert Q25.pair_bound
  (sideInsert Q22.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R21.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R20.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R19.pair_bound)
  (sideInsert Q17.pair_bound
  (sideInsert Q16.pair_bound
  (sideInsert Q15.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R14.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R13.pair_bound)
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R12.pair_bound)
  (sideInsert Q10.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R08.pair_bound)
  (sideInsert Q07.pair_bound
  (sideInsert (narrowSide (a:=67/100) (b:=69/100) (by norm_num) R06.pair_bound)
  (sideInsert Q05.pair_bound
  (sideInsert Q04.pair_bound
  (sideInsert Q03.pair_bound
  (sideInsert Q01.pair_bound
  (sideInsert Q00.pair_bound
  (shrinkSides (a:=67/100) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indices67 : ∀ n : Fin 55, n ∈ latePool67 := by decide +kernel
theorem allSide67 : ∀ n, SideOne (67/100) n := fun n => lateCover67 n (indices67 n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide67
