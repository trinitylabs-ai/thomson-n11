import Pack34
import Join854
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified35 := insert 854 certified34
def remaining9 := remaining10.erase 854
theorem partition35 : certified35.card = 35 ∧ remaining9.card = 9 ∧
    Disjoint certified35 remaining9 ∧ certified35 ∪ remaining9 = degreeSixIds.toFinset ∧
    remaining9 = {426,682,724,725,726,727,853,1155,1169} := by
  decide +kernel

theorem energy35 (g : ℕ) (hg : g ∈ certified35) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy854 p hc
  exact energy34 g h p hc

theorem complete35 : GraphObligations certified35 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy35 g hg p hc)

theorem rest9 (h : GraphObligations remaining9) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition35.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete35 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition35
#print axioms Thomson.Graph18.Joined.energy35
#print axioms Thomson.Graph18.Joined.complete35
#print axioms Thomson.Graph18.Joined.rest9
