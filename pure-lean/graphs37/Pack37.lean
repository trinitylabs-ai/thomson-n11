import Pack36
import Join1169
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified37 := insert 1169 certified36
def remaining7 := remaining8.erase 1169
theorem partition37 : certified37.card = 37 ∧ remaining7.card = 7 ∧
    Disjoint certified37 remaining7 ∧ certified37 ∪ remaining7 = degreeSixIds.toFinset ∧
    remaining7 = {426,682,724,725,726,727,1155} := by
  decide +kernel

theorem energy37 (g : ℕ) (hg : g ∈ certified37) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy1169 p hc
  exact energy36 g h p hc

theorem complete37 : GraphObligations certified37 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy37 g hg p hc)

theorem rest7 (h : GraphObligations remaining7) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition37.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete37 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition37
#print axioms Thomson.Graph18.Joined.energy37
#print axioms Thomson.Graph18.Joined.complete37
#print axioms Thomson.Graph18.Joined.rest7
