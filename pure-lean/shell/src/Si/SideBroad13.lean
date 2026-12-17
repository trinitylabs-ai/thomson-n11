import SideBandPrice
import ShellPhysicalKLBundleSideBroad

namespace Thomson.PackedShell.Stencil
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 4200000

def SideCovers (L : ℝ) (s : Finset (Fin 55)) : Prop := ∀ i ∈ s, SideOne L i

theorem sideInsert {a : ℝ} {s : Finset (Fin 55)} {i : Fin 55}
    (hi : SideOne a i) (hs : SideCovers a s) : SideCovers a (insert i s) := by
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · exact hi
  · exact hs _ h

theorem shrinkSides {a b : ℝ} {s : Finset (Fin 55)} (hab : a ≤ b)
    (hs : SideCovers b s) : SideCovers a s := fun i hi => narrowSide hab (hs i hi)

theorem mergeSides {a : ℝ} {s t : Finset (Fin 55)}
    (hs : SideCovers a s) (ht : SideCovers a t) : SideCovers a (s ∪ t) := by
  intro j hj
  rcases mem_union.mp hj with h | h
  · exact hs j h
  · exact ht j h

def side13 : Finset (Fin 55) := insert 11 (insert 27 (insert 39 (insert 23 (insert 18 verified8))))

theorem broad13 : SideCovers (37/50) side13 := by
  have lim : (37:ℝ)/50 ≤ 740000000002 / 10^12 := by norm_num
  exact sideInsert (sideBroad (n:=11) lim ⟨menu_test 11, by intro v hv r hr hu hc; exact P11.pair_bound hv hr hu hc⟩)
    (sideInsert (sideBroad (n:=27) lim ⟨menu_test 27, by intro v hv r hr hu hc; exact P27.pair_bound hv hr hu hc⟩)
    (sideInsert (sideBroad (n:=39) lim ⟨menu_test 39, by intro v hv r hr hu hc; exact P39.pair_bound hv hr hu hc⟩)
    (sideInsert (sideBroad (n:=23) lim ⟨menu_test 23, by intro v hv r hr hu hc; exact P23.pair_bound hv hr hu hc⟩)
    (sideInsert (sideBroad (n:=18) lim ⟨menu_test 18, by intro v hv r hr hu hc; exact P18.pair_bound hv hr hu hc⟩)
      (show SideCovers (37/50) verified8 from fun i hi => sideBroad lim (verified8_paid i hi))))))

theorem count13 : side13.card = 13 := by decide +kernel
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.broad13
#print axioms Thomson.PackedShell.Stencil.count13
#print axioms Thomson.PackedShell.Stencil.mergeSides
#print axioms Thomson.PackedShell.Stencil.shrinkSides
