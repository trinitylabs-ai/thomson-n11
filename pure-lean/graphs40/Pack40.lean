import Pack39
import Join426
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified40 := insert 426 certified39
def remaining4 := remaining5.erase 426
theorem partition40 : certified40.card = 40 ∧ remaining4.card = 4 ∧
    Disjoint certified40 remaining4 ∧ certified40 ∪ remaining4 = degreeSixIds.toFinset ∧
    remaining4 = {724,725,726,1155} := by
  decide +kernel

theorem energy40 (g : ℕ) (hg : g ∈ certified40) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy426 p hc
  exact energy39 g h p hc

theorem complete40 : GraphObligations certified40 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy40 g hg p hc)

theorem rest4 (h : GraphObligations remaining4) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition40.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete40 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition40
#print axioms Thomson.Graph18.Joined.energy40
#print axioms Thomson.Graph18.Joined.complete40
#print axioms Thomson.Graph18.Joined.rest4
