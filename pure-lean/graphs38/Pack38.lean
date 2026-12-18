import Pack37
import Join727
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified38 := insert 727 certified37
def remaining6 := remaining7.erase 727
theorem partition38 : certified38.card = 38 ∧ remaining6.card = 6 ∧
    Disjoint certified38 remaining6 ∧ certified38 ∪ remaining6 = degreeSixIds.toFinset ∧
    remaining6 = {426,682,724,725,726,1155} := by
  decide +kernel

theorem energy38 (g : ℕ) (hg : g ∈ certified38) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy727 p hc
  exact energy37 g h p hc

theorem complete38 : GraphObligations certified38 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy38 g hg p hc)

theorem rest6 (h : GraphObligations remaining6) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition38.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete38 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition38
#print axioms Thomson.Graph18.Joined.energy38
#print axioms Thomson.Graph18.Joined.complete38
#print axioms Thomson.Graph18.Joined.rest6
