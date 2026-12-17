import SideBroad13
import SideExtB15162034
import SideExtB38425051
import SideLateM000325
import SideLateM014952
import SideLateM051746
import SideLateM060737
import SideLateM081053
import SideLateM1226
import SideLateM130436
import SideLateM1928
import SideLateM201434
import SideLateM2145
import SideLateM2943
import SideLateM3035
import SideLateM332241
import SideLateM4854
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePool48 : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCover48 : SideCovers (12/25) latePool48 := (sideInsert M54.pair_bound
  (sideInsert M53.pair_bound
  (sideInsert M52.pair_bound
  (sideInsert (narrowSide (a:=12/25) (b:=69/100) (by norm_num) J51.pair_bound)
  (sideInsert (narrowSide (a:=12/25) (b:=1/2) (by norm_num) J50.pair_bound)
  (sideInsert M49.pair_bound
  (sideInsert M48.pair_bound
  (sideInsert M46.pair_bound
  (sideInsert M45.pair_bound
  (sideInsert M43.pair_bound
  (sideInsert (narrowSide (a:=12/25) (b:=1/2) (by norm_num) J42.pair_bound)
  (sideInsert M41.pair_bound
  (sideInsert (narrowSide (a:=12/25) (b:=1/2) (by norm_num) J38.pair_bound)
  (sideInsert M37.pair_bound
  (sideInsert M36.pair_bound
  (sideInsert M35.pair_bound
  (sideInsert M34.pair_bound
  (sideInsert M33.pair_bound
  (sideInsert M30.pair_bound
  (sideInsert M29.pair_bound
  (sideInsert M28.pair_bound
  (sideInsert M26.pair_bound
  (sideInsert M25.pair_bound
  (sideInsert M22.pair_bound
  (sideInsert M21.pair_bound
  (sideInsert M20.pair_bound
  (sideInsert M19.pair_bound
  (sideInsert M17.pair_bound
  (sideInsert (narrowSide (a:=12/25) (b:=1/2) (by norm_num) J16.pair_bound)
  (sideInsert (narrowSide (a:=12/25) (b:=1/2) (by norm_num) J15.pair_bound)
  (sideInsert M14.pair_bound
  (sideInsert M13.pair_bound
  (sideInsert M12.pair_bound
  (sideInsert M10.pair_bound
  (sideInsert M08.pair_bound
  (sideInsert M07.pair_bound
  (sideInsert M06.pair_bound
  (sideInsert M05.pair_bound
  (sideInsert M04.pair_bound
  (sideInsert M03.pair_bound
  (sideInsert M01.pair_bound
  (sideInsert M00.pair_bound
  (shrinkSides (a:=12/25) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indices48 : ∀ n : Fin 55, n ∈ latePool48 := by decide +kernel
theorem allSide48 : ∀ n, SideOne (12/25) n := fun n => lateCover48 n (indices48 n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide48
