import Pack40
import Join725
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified41 := insert 725 certified40
def remaining3 := remaining4.erase 725
theorem partition41 : certified41.card = 41 ∧ remaining3.card = 3 ∧
    Disjoint certified41 remaining3 ∧ certified41 ∪ remaining3 = degreeSixIds.toFinset ∧
    remaining3 = {724,726,1155} := by
  decide +kernel

theorem energy41 (g : ℕ) (hg : g ∈ certified41) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy725 p hc
  exact energy40 g h p hc

theorem complete41 : GraphObligations certified41 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy41 g hg p hc)

theorem rest3 (h : GraphObligations remaining3) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition41.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete41 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition41
#print axioms Thomson.Graph18.Joined.energy41
#print axioms Thomson.Graph18.Joined.complete41
#print axioms Thomson.Graph18.Joined.rest3
