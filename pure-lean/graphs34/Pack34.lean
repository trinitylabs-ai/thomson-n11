import Pack33
import Join963
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified34 := insert 963 certified33
def remaining10 := remaining11.erase 963
theorem partition34 : certified34.card = 34 ∧ remaining10.card = 10 ∧
    Disjoint certified34 remaining10 ∧ certified34 ∪ remaining10 = degreeSixIds.toFinset ∧
    remaining10 = {426,682,724,725,726,727,853,854,1155,1169} := by
  decide +kernel

theorem energy34 (g : ℕ) (hg : g ∈ certified34) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy963 p hc
  exact energy33 g h p hc

theorem complete34 : GraphObligations certified34 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy34 g hg p hc)

theorem rest10 (h : GraphObligations remaining10) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition34.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete34 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition34
#print axioms Thomson.Graph18.Joined.energy34
#print axioms Thomson.Graph18.Joined.complete34
#print axioms Thomson.Graph18.Joined.rest10
