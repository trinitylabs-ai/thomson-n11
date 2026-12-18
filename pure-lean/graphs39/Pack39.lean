import Pack38
import Join682
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified39 := insert 682 certified38
def remaining5 := remaining6.erase 682
theorem partition39 : certified39.card = 39 ∧ remaining5.card = 5 ∧
    Disjoint certified39 remaining5 ∧ certified39 ∪ remaining5 = degreeSixIds.toFinset ∧
    remaining5 = {426,724,725,726,1155} := by
  decide +kernel

theorem energy39 (g : ℕ) (hg : g ∈ certified39) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy682 p hc
  exact energy38 g h p hc

theorem complete39 : GraphObligations certified39 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy39 g hg p hc)

theorem rest5 (h : GraphObligations remaining5) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition39.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete39 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition39
#print axioms Thomson.Graph18.Joined.energy39
#print axioms Thomson.Graph18.Joined.complete39
#print axioms Thomson.Graph18.Joined.rest5
