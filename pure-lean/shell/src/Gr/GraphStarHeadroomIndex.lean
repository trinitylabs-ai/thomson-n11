import GraphStarHeadroom
import GraphStarPackingT0X1
import GraphStarPackingT2X4
import GraphStarPackingT5X7
import GraphStarPackingT8X9
import GraphStarPackingT10X11
import GraphStarPackingT12X13
import GraphStarPackingT14X16
import GraphStarMintTriad
import GraphStarMintReuse2
import GraphStarMintReuse3
import GraphStarMintReuse4
import GraphStarMintReuse5
import GraphStarMintReuse6
import GraphStarMintCell10
import GraphStarMintCell11
import GraphStarMintCell12
import GraphStarMintCell13
import GraphStarMintCell14
import GraphStarMintReuse15
import GraphStarMintReuse16
import GraphStarMintReuse17
import GraphStarMintReuse18
import GraphStarMintReuse19
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate
open Thomson.G725
noncomputable section
set_option maxRecDepth 56000
set_option maxHeartbeats 28000000
set_option Elab.async false
def indexBlock : ℕ → Window
 | 2 => Cell2.data
 | 3 => Cell3.data
 | 4 => Cell4.data
 | 5 => Cell5.data
 | 6 => Cell6.data
 | 7 => Cell7.data
 | 8 => Cell8.data
 | 9 => Cell9.data
 | 10 => Cell10.data
 | 11 => Cell11.data
 | 12 => Cell12.data
 | 13 => Cell13.data
 | 14 => Cell14.data
 | 15 => Cell15.data
 | 16 => Cell16.data
 | 17 => Cell17.data
 | 18 => Cell18.data
 | 19 => Cell19.data
 | _ => Cell2.data
def atlas : Catalogue where
  atSlot := indexBlock
  checked := by
    intro j hj
    have h : 2 ≤ j ∧ j ≤ 19 := by
      rcases hj with hm | ⟨ha, hb⟩
      · have hall : Trio.indices.all (fun k => decide (2 ≤ k ∧ k ≤ 19)) = true :=
          by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall j hm)
      · omega
    obtain ⟨hl,hh⟩ := h
    interval_cases j
    · exact Cell2.validated
    · exact Cell3.validated
    · exact Cell4.validated
    · exact Cell5.validated
    · exact Cell6.validated
    · exact Cell7.validated
    · exact Cell8.validated
    · exact Cell9.validated
    · exact Cell10.validated
    · exact Cell11.validated
    · exact Cell12.validated
    · exact Cell13.validated
    · exact Cell14.validated
    · exact Cell15.validated
    · exact Cell16.validated
    · exact Cell17.validated
    · exact Cell18.validated
    · exact Cell19.validated
def tables : Deck := [(Tail0.c,Tail0.data),
  (Tail1.c,Tail1.data),
  (Tail2.c,Tail2.data),
  (Tail3.c,Tail3.data),
  (Tail4.c,Tail4.data),
  (Tail5.c,Tail5.data),
  (Tail6.c,Tail6.data),
  (Tail7.c,Tail7.data),
  (Tail8.c,Tail8.data),
  (Tail9.c,Tail9.data),
  (Tail10.c,Tail10.data),
  (Tail11.c,Tail11.data),
  (Tail12.c,Tail12.data),
  (Tail13.c,Tail13.data),
  (Tail14.c,Tail14.data),
  (Tail15.c,Tail15.data),
  (Tail16.c,Tail16.data)]
theorem ordered : tables.map Prod.fst = Star.original := rfl
theorem billable : legalAll Tail0.slots (2^552) tables := by
  intro y h
  simp only [tables,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact Tail0.ok
  · exact Tail1.ok
  · exact Tail2.ok
  · exact Tail3.ok
  · exact Tail4.ok
  · exact Tail5.ok
  · exact Tail6.ok
  · exact Tail7.ok
  · exact Tail8.ok
  · exact Tail9.ok
  · exact Tail10.ok
  · exact Tail11.ok
  · exact Tail12.ok
  · exact Tail13.ok
  · exact Tail14.ok
  · exact Tail15.ok
  · exact Tail16.ok
  · contradiction
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.atlas
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.billable
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.ordered
