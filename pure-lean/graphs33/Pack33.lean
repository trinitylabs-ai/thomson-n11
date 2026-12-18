import Pack32
import Join257
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def certified33 := insert 257 certified32
def remaining11 := remaining12.erase 257
theorem partition33 : certified33.card = 33 ∧ remaining11.card = 11 ∧
    Disjoint certified33 remaining11 ∧ certified33 ∪ remaining11 = degreeSixIds.toFinset ∧
    remaining11 = {426,682,724,725,726,727,853,854,963,1155,1169} := by
  decide +kernel

theorem energy33 (g : ℕ) (hg : g ∈ certified33) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy257 p hc
  exact energy32 g h p hc

theorem complete33 : GraphObligations certified33 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy33 g hg p hc)

theorem rest11 (h : GraphObligations remaining11) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition33.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete33 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition33
#print axioms Thomson.Graph18.Joined.energy33
#print axioms Thomson.Graph18.Joined.complete33
#print axioms Thomson.Graph18.Joined.rest11
