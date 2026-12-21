import Reprice725
import RestCharts725
import MoreCharts725
import SealFocus20
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option Elab.async false
namespace SheetWave76725
noncomputable section

def value (d : Route725.Chart) (p : Points) (l u : Site → ℝ) (nu : Angular.Row → ℝ) : ℝ :=
  debit mesh725 rows725 (lowPay d p) (highPay d p) (crossPay d p) l u nu

structure CheckedGroup where
  key : ℕ
  chart : Route725.Chart
  valid : ∀ {p : Points}, physical p Face725 → Supports p (Input725.source key).domain →
    ∀ {l u : Site → ℝ} {nu : Angular.Row → ℝ},
    (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ u i) → (∀ r ∈ rows725, 0 ≤ nu r) →
    0 ≤ value chart p l u nu

def checked : List CheckedGroup :=
  [⟨0,chart0,@paid0⟩,
   ⟨1,chart1,@paid1⟩,
   ⟨2,chart2,@paid2⟩,
   ⟨3,chart3,@paid3⟩,
   ⟨4,chart4,@paid4⟩,
   ⟨5,chart5,@paid5⟩,
   ⟨6,chart6,@paid6⟩,
   ⟨7,chart7,@paid7⟩,
   ⟨8,chart8,@paid8⟩,
   ⟨9,chart9,@paid9⟩,
   ⟨10,chart10,@paid10⟩,
   ⟨11,chart11,@paid11⟩,
   ⟨12,chart12,@paid12⟩,
   ⟨13,chart13,@paid13⟩,
   ⟨14,chart14,@paid14⟩,
   ⟨15,chart15,@paid15⟩,
   ⟨16,chart16,@paid16⟩,
   ⟨17,chart17,@paid17⟩,
   ⟨18,chart18,@paid18⟩,
   ⟨19,chart19,@paid19⟩,
   ⟨20,chart20,@paid20⟩,
   ⟨21,chart21,@paid21⟩,
   ⟨22,chart22,@paid22⟩,
   ⟨23,chart23,@paid23⟩,
   ⟨24,chart24,@paid24⟩,
   ⟨25,chart25,@paid25⟩,
   ⟨26,chart26,@paid26⟩,
   ⟨27,chart27,@paid27⟩,
   ⟨28,chart28,@paid28⟩,
   ⟨29,chart29,@paid29⟩,
   ⟨30,chart30,@paid30⟩,
   ⟨31,chart31,@paid31⟩,
   ⟨32,chart32,@paid32⟩,
   ⟨33,chart33,@paid33⟩,
   ⟨34,chart34,@paid34⟩,
   ⟨35,chart35,@paid35⟩,
   ⟨36,chart36,@paid36⟩,
   ⟨37,chart37,@paid37⟩,
   ⟨38,chart38,@paid38⟩,
   ⟨39,chart39,@paid39⟩,
   ⟨40,chart40,@paid40⟩,
   ⟨41,chart41,@paid41⟩,
   ⟨42,chart42,@paid42⟩,
   ⟨43,chart43,@paid43⟩,
   ⟨44,chart44,@paid44⟩,
   ⟨45,chart45,@paid45⟩,
   ⟨46,chart46,@paid46⟩,
   ⟨47,chart47,@paid47⟩,
   ⟨48,chart48,@paid48⟩,
   ⟨49,chart49,@paid49⟩,
   ⟨50,chart50,@paid50⟩,
   ⟨51,chart51,@paid51⟩,
   ⟨52,chart52,@paid52⟩,
   ⟨53,chart53,@paid53⟩,
   ⟨54,chart54,@paid54⟩,
   ⟨55,chart55,@paid55⟩,
   ⟨56,chart56,@paid56⟩,
   ⟨57,chart57,@paid57⟩,
   ⟨58,chart58,@paid58⟩,
   ⟨59,chart59,@paid59⟩,
   ⟨60,chart60,@paid60⟩,
   ⟨61,chart61,@paid61⟩,
   ⟨62,chart62,@paid62⟩,
   ⟨63,chart63,@paid63⟩,
   ⟨64,chart64,@paid64⟩,
   ⟨65,chart65,@paid65⟩,
   ⟨66,chart66,@paid66⟩,
   ⟨67,chart67,@paid67⟩,
   ⟨68,chart68,@paid68⟩,
   ⟨69,chart69,@paid69⟩,
   ⟨70,chart70,@paid70⟩,
   ⟨71,chart71,@paid71⟩,
   ⟨72,chart72,@paid72⟩,
   ⟨73,chart73,@paid73⟩,
   ⟨74,chart74,@paid74⟩,
   ⟨75,chart75,@paid75⟩]

def pending : List ℕ := []

theorem partition : checked.length = 76 ∧ pending.length = 0 ∧
    (List.range 76).all (fun k => decide (k ∈ pending ∨ k ∈ checked.map CheckedGroup.key)) = true ∧
    ((checked.map CheckedGroup.key).flatMap (fun k => (Input725.source k).rows)).length = 402 ∧
    (pending.flatMap (fun k => (Input725.source k).rows)).length = 0 := by decide +kernel

theorem pick (k : ℕ) (hk : k < 76) :
    k ∈ pending ∨ ∃ r ∈ checked, r.key = k := by
  have a : k ∈ List.range 76 := List.mem_range.mpr hk
  have h := of_decide_eq_true (List.all_eq_true.mp partition.2.2.1 k a)
  exact h.imp_right List.mem_map.mp
end
end SheetWave76725

namespace CorridorQ.Physical725.Reprice
open Thomson.Price725 Thomson.Price725.Scalar
noncomputable section

/-- Expansion and residual payment for a row. Its angular term is explicit.
    A physical COLD witness and a coefficient calculation are still needed. -/
def expansionWave76 (g : SheetWave76725.CheckedGroup) (i : ℕ) : Prop :=
  ∀ (r : Array725.Line), r ∈ Array725.data → r.k = g.key → r.i = i →
  ∀ (w : Coef), table[i]? = some w → ∀ t : Tables i,
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
    Supports p (source g.key).domain → ∀ n, fit p n →
    ∃ (s : Scheme t p) (l u : Site → ℝ) (nu : Angular.Row → ℝ),
    (∀ j, 0 ≤ l j) ∧ (∀ j, 0 ≤ u j) ∧ (∀ j ∈ rows725, 0 ≤ nu j) ∧
    (head w:ℝ)/(den w:ℝ) + ChordPrice.paid p (source g.key).domain r.ps +
      rest (source g.key) p n s + SheetWave76725.value g.chart p l u nu ≤
        (Thomson.Price725.unit:ℝ)*objective (atEntry i) p

theorem consumeWave76 (g : SheetWave76725.CheckedGroup) (i : ℕ) (h : expansionWave76 g i) : Balance g.key i := by
  intro r hr rk ri w hw t p hp he hd n hn
  obtain ⟨s,l,u,nu,hl,hu,hnu,hb⟩ := h r hr rk ri w hw t p hp he hd n hn
  exact ⟨s,(le_add_of_nonneg_right (g.valid hp hd hl hu hnu)).trans hb⟩

theorem registered_with_anglesWave76
    (h : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows, expansionWave76 g i)
    (rem : ∀ k ∈ SheetWave76725.pending, ∀ i ∈ (source k).rows, Balance k i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine registered ?_ p hn
  intro k hk
  rcases SheetWave76725.pick k hk with hj|⟨g,hg,rfl⟩
  · exact rem _ hj
  · exact fun i hi => consumeWave76 g i (h g hg i hi)
end
end CorridorQ.Physical725.Reprice
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.SheetWave76725.partition
#print axioms Thomson.Graph18.Joined.SheetWave76725.pick
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.consumeWave76
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.registered_with_anglesWave76
