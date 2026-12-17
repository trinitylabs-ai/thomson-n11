import SideBroad13
import SideExtB38425051
import SideLateR00
import SideLateR01
import SideLateR03
import SideLateR04
import SideLateR05
import SideLateR06
import SideLateR07
import SideLateR08
import SideLateR10
import SideLateR12
import SideLateR13
import SideLateR1420
import SideLateR15
import SideLateR16
import SideLateR17
import SideLateR19
import SideLateR21
import SideLateR22
import SideLateR25
import SideLateR26
import SideLateR28
import SideLateR29
import SideLateR30
import SideLateR343833
import SideLateR35
import SideLateR36
import SideLateR37
import SideLateR41
import SideLateR43
import SideLateR45
import SideLateR46
import SideLateR48
import SideLateR49
import SideLateR52
import SideLateR53
import SideLateR54
import SideLateS42
import SideLateS50
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePool69 : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCover69 : SideCovers (69/100) latePool69 := (sideInsert R54.pair_bound
  (sideInsert R53.pair_bound
  (sideInsert R52.pair_bound
  (sideInsert J51.pair_bound
  (sideInsert (narrowSide (a:=69/100) (b:=37/50) (by norm_num) S50.pair_bound)
  (sideInsert R49.pair_bound
  (sideInsert R48.pair_bound
  (sideInsert R46.pair_bound
  (sideInsert R45.pair_bound
  (sideInsert R43.pair_bound
  (sideInsert (narrowSide (a:=69/100) (b:=37/50) (by norm_num) S42.pair_bound)
  (sideInsert R41.pair_bound
  (sideInsert R38.pair_bound
  (sideInsert R37.pair_bound
  (sideInsert R36.pair_bound
  (sideInsert R35.pair_bound
  (sideInsert R34.pair_bound
  (sideInsert R33.pair_bound
  (sideInsert R30.pair_bound
  (sideInsert R29.pair_bound
  (sideInsert R28.pair_bound
  (sideInsert R26.pair_bound
  (sideInsert R25.pair_bound
  (sideInsert R22.pair_bound
  (sideInsert R21.pair_bound
  (sideInsert R20.pair_bound
  (sideInsert R19.pair_bound
  (sideInsert R17.pair_bound
  (sideInsert R16.pair_bound
  (sideInsert R15.pair_bound
  (sideInsert R14.pair_bound
  (sideInsert R13.pair_bound
  (sideInsert R12.pair_bound
  (sideInsert R10.pair_bound
  (sideInsert R08.pair_bound
  (sideInsert R07.pair_bound
  (sideInsert R06.pair_bound
  (sideInsert R05.pair_bound
  (sideInsert R04.pair_bound
  (sideInsert R03.pair_bound
  (sideInsert R01.pair_bound
  (sideInsert R00.pair_bound
  (shrinkSides (a:=69/100) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indices69 : ∀ n : Fin 55, n ∈ latePool69 := by decide +kernel
theorem allSide69 : ∀ n, SideOne (69/100) n := fun n => lateCover69 n (indices69 n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide69
