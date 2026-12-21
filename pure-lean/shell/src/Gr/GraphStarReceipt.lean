import GraphStarCeiling
import GraphStarExchange
import GraphStarGross
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open Envelope725 PhysicalAngle725 Span725 Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Market

structure Request where
  a : ℕ
  b : ℕ
  moves : List Order
  μDen : ℕ
  yDen : ℕ
  μFee : ℕ
  yFee : ℕ
  unit : ℕ

def valid {i : ℕ} (t : Tables i) (q : Request) : Bool :=
  Average.clearance q.μDen (billM t q.a q.b ++ (joined q.moves).muRows) q.μFee q.unit &&
  acceptable q.yDen (billT t q.a q.b ++ (joined q.moves).triRows) q.yFee q.unit

def posted (q : Request) := (one q.μFee q.unit :: one q.yFee q.unit ::
  (joined q.moves).localRows)

theorem deliver {i : ℕ} (t : Tables i) (r : Array725.Line) (q : Request)
    (hv : valid t q = true) : Quoted t r q.a q.b (posted q) := by
  intro p hp he hd n hn x hx
  obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp hv
  have hu := Average.overhead hp he hm
  have hy := fee hp.1 ht
  have hs : tally p x (joined q.moves) = 0 := balance hp hx q.moves
  have hz := gross hp t q.a q.b
  have id : x 0 = 1 := rfl
  rw [append_prices] at hu hy
  unfold tally at hs
  change (q.a:ℝ) / q.b * _ ≤ Collection.total x (posted q)
  rw [posted,Collection.total,Collection.total,one_eq,one_eq,id,mul_one,mul_one]
  simp only [valQ,Int.cast_natCast]
  linarith only [hu,hy,hs,hz]

theorem conclusion (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked)
    (i : ℕ) (t : Tables i) {r : Array725.Line} (hr : r ∈ Array725.data)
    (kr : r.k = g.key) (ir : r.i = i) {w : Coef} (hw : table[i]? = some w)
    (D : ℕ) (changes : List Conversion) (q : Request)
    (hv : valid t q = true)
    (ok : netOK g i r w (prefixPlan t r D changes (posted q)) = true) :
    ∃ v : Plan, Checked g i v ∧ ∀ t' : Tables i, Costed (source g.key) t' v :=
  finalRow g hg i t hr kr ir hw D changes (deliver t r q hv) ok
end Market
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Market.conclusion
