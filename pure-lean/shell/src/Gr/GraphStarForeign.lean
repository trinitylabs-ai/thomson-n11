import GraphStarSame
import GraphStarBook
import GraphStarPivot
import GraphStarBV
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Foreign
open Thomson.Radix.Four

/-- The fixed-size catalogue is common to all 402 rows. -/
def CheckedBV : Prop := ∀ k : ℕ, k < 8 → Harm.test k (9-k) = true

def indexPay {i : ℕ} (t : Tables i) (j : ℕ) : ℕ :=
  -- Nonnegative multipliers for the actual (unscaled) PSD generators.
  let scales : List ℕ := [9903520314283042199192993792,9903520314283042199192993792,780853106712406737989664768,448142556157220564427079680,1135536428770074636226396160,2342559320137220076530040832,3406609286310223908679188480,1916639443748634608070033408,3159936376544159155638763520,1384531301154789148200009728,528749468633685838165704704,126918848943065502509432832,44482220390410076135882752,10715652002555218221858816,4390005149637845723381760,482607149592753915077591040,466856424789884494585790464,1333875499399669905994285056,1628916822150348560354246656,1628916822150348560354246656]
  Capsule725.get (PriceCodec725.tape i) (t.e.codes.length+j) * scales[j]?.getD 0 / 2^93

def forPairs (j : ℕ) (b : GlobalGram.Block) (v : ℕ) : Arm :=
  if j < 2 then Average.plusArm b (decide (j=0)) v blockUnit else (1,[])

def forThree (j : ℕ) (b : GlobalGram.Block) (v : ℕ) : Arm :=
  if j ∈ Trio.indices then Trio.coneT j b v blockUnit else
  if j-7 < 8 ∧ 7 ≤ j then
    contract (readGlobal b) (Harm.kernel (j-7) (9-(j-7))) v (180*2^36*blockUnit)
  else (1,[])

def book {i : ℕ} (t : Tables i) (f : ℕ → GlobalGram.Block → ℕ → Arm) : List Arm :=
  (List.finRange t.block.blocks.length).map fun j => f j.val t.block.blocks[j] (indexPay t j.val)

theorem sum_pos {p : Config} {i : ℕ} (t : Tables i) {x : ℕ → ℝ}
    (f : ℕ → GlobalGram.Block → ℕ → Arm)
    (h : ∀ j b v, GlobalGram.check b = true → 0 ≤ Thomson.Radix.Collection.price x (f j b v)) :
    0 ≤ Collection.total x (book t f) := by
  apply nonnegative_list
  exact fun j => h _ _ _ (List.all_eq_true.mp t.block.checked _ (List.getElem_mem j.isLt))

theorem pairs {p : Config} (hp : physical p Face725) {i : ℕ} (t : Tables i) :
    0 ≤ Collection.total (Average.μ p) (book t forPairs) := by
  apply sum_pos (p := p)
  intro j b v hb
  unfold forPairs
  split
  · exact Average.pairNonneg hp b hb _ _ _
  · simp [Thomson.Radix.Collection.price,Thomson.Radix.value]

theorem triples {p : Config} (hp : physical p Face725) {i : ℕ} (t : Tables i)
    (hv : CheckedBV) :
    0 ≤ Collection.total (sample p) (book t forThree) := by
  apply sum_pos (p := p)
  intro j b v hb
  unfold forThree
  split
  · exact Trio.sosT hp _ (by assumption) _ hb _ _
  · split
    · exact contracted _ _ _ _ _ (certGlobal hb) (Harm.okBV hp _ _ (by omega) (hv _ (by omega)))
    · simp [Thomson.Radix.Collection.price,Thomson.Radix.value]
end Foreign
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Foreign.triples
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Foreign.pairs
