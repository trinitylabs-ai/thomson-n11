import GraphStarSettlement
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false


private theorem within {α : Type} {xs : List α} {f : α → ℕ}
    (order : xs.map f = List.range 402) (i : Fin 402) : i.val < xs.length := by
  have hh := congrArg List.length order
  rw [List.length_map,List.length_range] at hh
  rw [hh]
  exact i.isLt

private theorem id_at {α : Type} {xs : List α} {f : α → ℕ}
    (order : xs.map f = List.range 402) (i : Fin 402) :
    f (xs[i.val]'(within order i)) = i.val := by
  have k := congrArg (fun r : List ℕ => r[i.val]?) order
  have a := within order i
  have b : i.val < (List.range 402).length := by simpa using i.isLt
  change (xs.map f)[i.val]? = (List.range 402)[i.val]? at k
  rw [List.getElem?_map, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at k
  simpa using k

def fetch (i : Fin 402) : Tables i.val where
  e := G725Local.entries[i.val]'(within G725Local.all402.1 i)
  he := List.getElem_mem _
  ie := id_at G725Local.all402.1 i
  block := GlobalGram.ledger[i.val]'(within GlobalGram.all_prices.1 i)
  hb := List.getElem_mem _
  ib := id_at GlobalGram.all_prices.1 i
  width := (GlobalGram.all_prices.2 _ (List.getElem_mem _)).1
  soc := ExactSoc.rows[i.val]'(within ExactSoc.all402.1 i)
  hr := List.getElem_mem _
  ir := id_at ExactSoc.all402.1 i

theorem actualTable (i : Fin 402) (t : Tables i.val) : t = fetch i := singleTable _ _
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.fetch
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.actualTable
