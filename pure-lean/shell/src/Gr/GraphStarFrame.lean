import GraphStarWindow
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
open Thomson.R731.Sq.Cold725
namespace Plate
structure Catalogue where
  atSlot : ℕ → Window
  checked : ∀ j, allowed j → Sound j (atSlot j)

def row (v : List Vec) (j : ℕ) := v.getD j []

def matched {i : ℕ} (t : Tables i) (f : Catalogue) (v : List Vec) :=
  (List.finRange t.block.blocks.length).all fun j =>
    small j.val (f.atSlot j.val) t.block.blocks[j] (row v j.val)
def rewritten {i : ℕ} (t : Tables i) (v : List Vec) :=
  Foreign.book t (fun j _ n => compact j (row v j) n)
theorem swapPrice {p : Config} (hp : physical p Face725) {i : ℕ} {t : Tables i}
    {f : Catalogue} {v : List Vec} (h : matched t f v = true) :
    Collection.total (Four.sample p) (Foreign.book t Foreign.forThree) =
      Collection.total (Four.sample p) (rewritten t v) := by
  let L := List.finRange t.block.blocks.length
  have item (j : Fin t.block.blocks.length) (hj : j ∈ L) :
      Thomson.Radix.Collection.price (Four.sample p) (Foreign.forThree j.val t.block.blocks[j] (Foreign.indexPay t j.val)) =
      Thomson.Radix.Collection.price (Four.sample p) (compact j.val (row v j.val) (Foreign.indexPay t j.val)) := by
    by_cases ha : allowed j.val
    · exact exchange hp (f.checked _ ha) _ (List.all_eq_true.mp h _ hj)
    · rw [compact,if_neg ha]
      unfold allowed at ha
      rw [Foreign.forThree,if_neg (not_or.mp ha).1,if_neg (not_or.mp ha).2]
  have aux (s : List (Fin t.block.blocks.length)) (hs : ∀ j ∈ s, j ∈ L) :
      Collection.total (Four.sample p) (s.map (fun j => Foreign.forThree j.val t.block.blocks[j] (Foreign.indexPay t j.val))) =
      Collection.total (Four.sample p) (s.map (fun j => compact j.val (row v j.val) (Foreign.indexPay t j.val))) := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      rw [List.map_cons,List.map_cons,Collection.total,Collection.total,item j (hs _ (by simp)),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))]
  exact aux L (fun _ a => a)

def newBill {i : ℕ} (t : Tables i) (a b : ℕ) (v : List Vec) (h : List Arm) :=
  let u : ℤ := a * (t.soc.p:ℤ)
  let d := 2*b*t.soc.d
  Market.baseRow (-u) d :: Market.pay (-u) d localT ::
    (Market.payAll a (2*b) h ++ rewritten t v)

def tailMatch {i : ℕ} (t : Tables i) (h : List Arm) :=
  ∀ {p : Config}, OnUnitSphere p →
    Collection.total (Four.sample p) (Project.pack t.soc) = Collection.total (Four.sample p) h

theorem convertBill {p : Config} (hp : physical p Face725) {i : ℕ} {t : Tables i}
    {f : Catalogue} {v : List Vec} (h : matched t f v = true) {hs : List Arm} (m : tailMatch t hs) (a b : ℕ) :
    Collection.total (Four.sample p) (Market.billT t a b) =
      Collection.total (Four.sample p) (newBill t a b v hs) := by
  simp only [Market.billT,newBill,Collection.total,append_prices,Market.paySum,m hp.1,swapPrice hp h]
end Plate

namespace Market
theorem forward {i : ℕ} (t : Tables i) (r : Array725.Line) (q : Request)
    (hm : Average.clearance q.μDen (billM t q.a q.b ++ (joined q.moves).muRows) q.μFee q.unit = true)
    (ht : ∀ {p : Config}, physical p Face725 →
      Collection.total (Four.sample p) (billT t q.a q.b ++ (joined q.moves).triRows) ≤ (q.yFee:ℝ)/q.unit) :
    Quoted t r q.a q.b (posted q) := by
  intro p hp he hd n hn x hx
  have hu := Average.overhead hp he hm
  have hy := ht hp
  have hs : tally p x (joined q.moves) = 0 := balance hp hx q.moves
  have hz := gross hp t q.a q.b
  have id : x 0 = 1 := rfl
  rw [append_prices] at hu hy
  unfold tally at hs
  change (q.a:ℝ) / q.b * _ ≤ Collection.total x (posted q)
  rw [posted,Collection.total,Collection.total,one_eq,one_eq,id,mul_one,mul_one]
  simp only [valQ,Int.cast_natCast]
  linarith only [hu,hy,hs,hz]
end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.convertBill
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.forward
