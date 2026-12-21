import GraphStarTally
import GraphStarFront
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

open Thomson.G725 Thomson.Label725
namespace Plate
open Market
def tripTest {i : ℕ} (t : Tables i) (q : Request) (v : List Vec) (z : Vec) :=
  acceptable q.yDen (newBill t q.a q.b v (pay1 t.soc z) ++ (joined q.moves).triRows) q.yFee q.unit

theorem allThree {u : Digits.Code} {b : ℕ} {s : Deck} {f : Catalogue}
    (h : legalAll u b s) (he : s.map Prod.fst = Star.original)
    {i : ℕ} (t : Tables i) (q : Request) (r : Array725.Line) (v : List Vec) (z : Vec)
    (hm : Average.clearance q.μDen (billM t q.a q.b ++ (joined q.moves).muRows) q.μFee q.unit = true)
    (ok : countOK t.soc.ch s = true)
    (hs : Digits.same b (lineSum t.soc.ch s) (Digits.line u b z) = true)
    (hf : matched t f v = true) (hb : tripTest t q v z = true) :
    Quoted t r q.a q.b (posted q) := by
  apply Market.forward _ _ _ hm
  intro p hp
  unfold tripTest at hb
  have feeT := fee hp.1 hb
  rw [append_prices] at feeT
  rw [append_prices,convertBill hp hf (paidOnce h he t ok hs)]
  exact feeT
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.allThree
