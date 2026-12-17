import SideBroad13
import SideExtB1422
import SideExtB15162034
import SideExtB38425051
import SideExtB3313
import SideExtB3641
import SideExtB0501
import SideExtB1737
import SideExtB0407
import SideExtB4349
import SideExtB0646
import SideExtB0812
import SideExtB1053
import SideExtB2629
import SideExtB0003
import SideExtB2125
import SideExtB2845
import SideExtB3048
import SideExtB19

namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 6600000
set_option maxRecDepth 20000
def pool52 : Finset (Fin 55) := (insert (19:Fin 55) (insert (48:Fin 55) (insert (30:Fin 55) (insert (45:Fin 55) (insert (28:Fin 55) (insert (25:Fin 55) (insert (21:Fin 55) (insert (3:Fin 55) (insert (0:Fin 55) (insert (29:Fin 55) (insert (26:Fin 55) (insert (53:Fin 55) (insert (10:Fin 55) (insert (12:Fin 55) (insert (8:Fin 55) (insert (46:Fin 55) (insert (6:Fin 55) (insert (49:Fin 55) (insert (43:Fin 55) (insert (7:Fin 55) (insert (4:Fin 55) (insert (37:Fin 55) (insert (17:Fin 55) (insert (1:Fin 55) (insert (5:Fin 55) (insert (41:Fin 55) (insert (36:Fin 55) (insert (13:Fin 55) (insert (33:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (42:Fin 55) (insert (38:Fin 55) (insert (34:Fin 55) (insert (20:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (22:Fin 55) (insert (14:Fin 55) side13)))))))))))))))))))))))))))))))))))))))
theorem price52 : SideCovers (21/50) pool52 := (sideInsert J19.pair_bound
 (sideInsert J48.pair_bound
 (sideInsert J30.pair_bound
 (sideInsert J45.pair_bound
 (sideInsert J28.pair_bound
 (sideInsert J25.pair_bound
 (sideInsert J21.pair_bound
 (sideInsert J03.pair_bound
 (sideInsert J00.pair_bound
 (sideInsert J29.pair_bound
 (sideInsert J26.pair_bound
 (sideInsert J53.pair_bound
 (sideInsert J10.pair_bound
 (sideInsert J12.pair_bound
 (sideInsert J08.pair_bound
 (sideInsert J46.pair_bound
 (sideInsert J06.pair_bound
 (sideInsert J49.pair_bound
 (sideInsert J43.pair_bound
 (sideInsert J07.pair_bound
 (sideInsert J04.pair_bound
 (sideInsert J37.pair_bound
 (sideInsert J17.pair_bound
 (sideInsert J01.pair_bound
 (sideInsert J05.pair_bound
 (sideInsert J41.pair_bound
 (sideInsert J36.pair_bound
 (sideInsert J13.pair_bound
 (sideInsert J33.pair_bound
 (sideInsert (narrowSide (a:=21/50) (b:=69/100) (by norm_num) J51.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=1/2) (by norm_num) J50.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=1/2) (by norm_num) J42.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=1/2) (by norm_num) J38.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=9/20) (by norm_num) J34.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=9/20) (by norm_num) J20.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=1/2) (by norm_num) J16.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=1/2) (by norm_num) J15.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=9/20) (by norm_num) J22.pair_bound)
 (sideInsert (narrowSide (a:=21/50) (b:=9/20) (by norm_num) J14.pair_bound)
 (shrinkSides (a:=21/50) (by norm_num) broad13))))))))))))))))))))))))))))))))))))))))
theorem todo52 : ∀ n : Fin 55, n ∈ pool52 ↔ n ≠ 35 ∧ n ≠ 52 ∧ n ≠ 54 := by decide +kernel
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.price52
#print axioms Thomson.PackedShell.Stencil.todo52
