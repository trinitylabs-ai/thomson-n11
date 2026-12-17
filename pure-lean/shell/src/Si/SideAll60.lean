import SideBroad13
import SideExtB38425051
import SideLateN033814
import SideLateN0433
import SideLateN05
import SideLateN06
import SideLateN073416
import SideLateN08
import SideLateN15
import SideLateN17
import SideLateN21
import SideLateN224250
import SideLateN25
import SideLateN36
import SideLateN41
import SideLateN45
import SideLateN4620
import SideLateN52
import SideLateO00
import SideLateO01
import SideLateO10
import SideLateO12
import SideLateO13
import SideLateO19
import SideLateO26
import SideLateO28
import SideLateO29
import SideLateO30
import SideLateO35
import SideLateO37
import SideLateO43
import SideLateO48
import SideLateO49
import SideLateO53
import SideLateO54
namespace Thomson.PackedShell.Stencil
set_option maxHeartbeats 8600000
set_option maxRecDepth 30000
def latePool60 : Finset (Fin 55) := (insert (54:Fin 55) (insert (53:Fin 55) (insert (52:Fin 55) (insert (51:Fin 55) (insert (50:Fin 55) (insert (49:Fin 55) (insert (48:Fin 55) (insert (46:Fin 55) (insert (45:Fin 55) (insert (43:Fin 55) (insert (42:Fin 55) (insert (41:Fin 55) (insert (38:Fin 55) (insert (37:Fin 55) (insert (36:Fin 55) (insert (35:Fin 55) (insert (34:Fin 55) (insert (33:Fin 55) (insert (30:Fin 55) (insert (29:Fin 55) (insert (28:Fin 55) (insert (26:Fin 55) (insert (25:Fin 55) (insert (22:Fin 55) (insert (21:Fin 55) (insert (20:Fin 55) (insert (19:Fin 55) (insert (17:Fin 55) (insert (16:Fin 55) (insert (15:Fin 55) (insert (14:Fin 55) (insert (13:Fin 55) (insert (12:Fin 55) (insert (10:Fin 55) (insert (8:Fin 55) (insert (7:Fin 55) (insert (6:Fin 55) (insert (5:Fin 55) (insert (4:Fin 55) (insert (3:Fin 55) (insert (1:Fin 55) (insert (0:Fin 55) side13))))))))))))))))))))))))))))))))))))))))))
theorem lateCover60 : SideCovers (3/5) latePool60 := (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O54.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O53.pair_bound)
  (sideInsert N52.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=69/100) (by norm_num) J51.pair_bound)
  (sideInsert N50.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O49.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O48.pair_bound)
  (sideInsert N46.pair_bound
  (sideInsert N45.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O43.pair_bound)
  (sideInsert N42.pair_bound
  (sideInsert N41.pair_bound
  (sideInsert N38.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O37.pair_bound)
  (sideInsert N36.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O35.pair_bound)
  (sideInsert N34.pair_bound
  (sideInsert N33.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O30.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O29.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O28.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O26.pair_bound)
  (sideInsert N25.pair_bound
  (sideInsert N22.pair_bound
  (sideInsert N21.pair_bound
  (sideInsert N20.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O19.pair_bound)
  (sideInsert N17.pair_bound
  (sideInsert N16.pair_bound
  (sideInsert N15.pair_bound
  (sideInsert N14.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O13.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O12.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O10.pair_bound)
  (sideInsert N08.pair_bound
  (sideInsert N07.pair_bound
  (sideInsert N06.pair_bound
  (sideInsert N05.pair_bound
  (sideInsert N04.pair_bound
  (sideInsert N03.pair_bound
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O01.pair_bound)
  (sideInsert (narrowSide (a:=3/5) (b:=16/25) (by norm_num) O00.pair_bound)
  (shrinkSides (a:=3/5) (by norm_num) broad13)))))))))))))))))))))))))))))))))))))))))))
theorem indices60 : ∀ n : Fin 55, n ∈ latePool60 := by decide +kernel
theorem allSide60 : ∀ n, SideOne (3/5) n := fun n => lateCover60 n (indices60 n)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide60
