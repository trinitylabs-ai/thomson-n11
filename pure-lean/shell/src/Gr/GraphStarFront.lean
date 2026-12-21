import GraphStarFinal
import GraphStarTable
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

namespace Balance

def Done (i : ℕ) :=
  ∀ g ∈ SheetWave76725.checked, i ∈ (source g.key).rows → Covered g i

theorem checkedRow (i : ℕ) (t : Tables i) (r : Array725.Line) (g : SheetWave76725.CheckedGroup)
    (w : Coef) (hr : Array725.data[i]? = some r) (hg : SheetWave76725.checked[r.k]? = some g)
    (hw : table[i]? = some w) (D : ℕ) (changes : List Conversion) {extra : List Arm}
    {a b : ℕ} (hc : Quoted t r a b extra)
    (ht : netOK g i r w (prefixPlan t r D changes extra)) : Done i := by
  intro g' hg' hi r' hr' hk he w' hw' t'
  have er := Option.some.inj (hr.symm.trans (chordAt hr' he))
  subst r'
  have hj : SheetWave76725.checked[r.k]? = some g' := hk.symm ▸ chartAt hg'
  have eg := Option.some.inj (hg.symm.trans hj)
  subst g'
  obtain ⟨v,hv,hp⟩ := finalRow g hg' i t hr' hk he hw D changes hc ht
  exact plan_sound g hg' i hi v hv hp r hr' hk he w' hw' t'

theorem fromList (h : ∀ i ∈ List.range 402, Done i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  apply from_arms _ p hn
  intro g hg i hi
  exact h i (List.mem_range.mpr (validRows g.key (Settlement76.checked_index g hg) i hi)) g hg hi

end Balance
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Balance.checkedRow
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Balance.fromList
