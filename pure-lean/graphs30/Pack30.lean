import Pack29
import Mesh438B

namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def certified30 := insert 438 certified29
def remaining14 := remaining15.erase 438
theorem partition30 : certified30.card = 30 ∧ remaining14.card = 14 ∧
    Disjoint certified30 remaining14 ∧ certified30 ∪ remaining14 = degreeSixIds.toFinset ∧
    remaining14 = {172,257,426,486,682,724,725,726,727,853,854,963,1155,1169} := by
  decide +kernel

theorem energy30 (g : ℕ) (hg : g ∈ certified30) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact Deg.G438.energy438 p hc
  · exact energy29 g h p hc

theorem complete30 : GraphObligations certified30 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy30 g hg p hc)

theorem rest14 (h : GraphObligations remaining14) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition30.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete30 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition30
#print axioms Thomson.Graph18.Joined.energy30
#print axioms Thomson.Graph18.Joined.complete30
#print axioms Thomson.Graph18.Joined.rest14
