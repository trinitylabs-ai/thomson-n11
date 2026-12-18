import Pack35
import Join853
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified36 := insert 853 certified35
def remaining8 := remaining9.erase 853
theorem partition36 : certified36.card = 36 ∧ remaining8.card = 8 ∧
    Disjoint certified36 remaining8 ∧ certified36 ∪ remaining8 = degreeSixIds.toFinset ∧
    remaining8 = {426,682,724,725,726,727,1155,1169} := by
  decide +kernel

theorem energy36 (g : ℕ) (hg : g ∈ certified36) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy853 p hc
  exact energy35 g h p hc

theorem complete36 : GraphObligations certified36 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy36 g hg p hc)

theorem rest8 (h : GraphObligations remaining8) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition36.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete36 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition36
#print axioms Thomson.Graph18.Joined.energy36
#print axioms Thomson.Graph18.Joined.complete36
#print axioms Thomson.Graph18.Joined.rest8
