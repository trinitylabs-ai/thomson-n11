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

namespace Overlay
def bonus {i : ℕ} (t : Tables i) (r : Array725.Line) (vs : List Arm) : Prop :=
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU → Supports p (source r.k).domain →
  ∀ n, fit p n → let x := applySlot (routed (localScale (source r.k) r)) p n
                 rooted p x → 0 ≤ Collection.total x vs

theorem combine {i : ℕ} {t : Tables i} {r : Array725.Line} {a b : ℕ} {v w : List Arm}
    (h : Quoted t r a b v) (e : bonus t r w) : Quoted t r a b (v ++ w) := by
  intro p hp he hd n hn x hx
  rw [append_prices]
  exact (h p hp he hd n hn hx).trans (le_add_of_nonneg_right (e p hp he hd n hn hx))

theorem together {i : ℕ} {t : Tables i} {r : Array725.Line} {v w : List Arm}
    (h : bonus t r v) (e : bonus t r w) : bonus t r (v ++ w) := by
  intro p hp he hd n hn x hx
  rw [append_prices]
  exact add_nonneg (h p hp he hd n hn hx) (e p hp he hd n hn hx)

/-- An independent signed Laurent correction on the original 55 intervals.
The coefficients are arbitrary. Only the checked tags and polynomial signs matter. -/
def safe (fs : List Fact) (cs : List Laurent725.Pair) :=
  ChordPrice.fit fs cs && cs.all Laurent725.pass &&
  decide (0 ≤ (cs.map Laurent725.Pair.given).sum)

theorem correction {i : ℕ} (t : Tables i) {r : Array725.Line} (hr : r ∈ Array725.data)
    (cs : List Laurent725.Pair) (h : safe (source r.k).domain cs = true) :
    bonus t r (quotes (source r.k).domain cs) := by
  intro p hp he hd n hn x hx
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
  have k := ChordPrice.whole p hp.1 cs h.1.2 _ hd h.1.1
  have hi := everyLine r hr
  unfold checkPage at hi
  have j : represents p x (source r.k).domain := ready_sound hp n hi
  rw [← paid_as_arms j h.1.2]
  apply le_trans _ k
  exact_mod_cast h.2

end Overlay
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Overlay.correction
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Overlay.combine
