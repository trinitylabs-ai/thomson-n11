import Pack30
import Join172
import Join486
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def certified32 := insert 486 (insert 172 certified30)
def remaining12 := (remaining14.erase 486).erase 172
theorem partition32 : certified32.card = 32 ∧ remaining12.card = 12 ∧
    Disjoint certified32 remaining12 ∧ certified32 ∪ remaining12 = degreeSixIds.toFinset ∧
    remaining12 = {257,426,682,724,725,726,727,853,854,963,1155,1169} := by
  decide +kernel

theorem energy32 (g : ℕ) (hg : g ∈ certified32) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy486 p hc
  rcases Finset.mem_insert.mp h with h|h
  · subst g
    exact energy172 p hc
  exact energy30 g h p hc

theorem complete32 : GraphObligations certified32 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy32 g hg p hc)

theorem rest12 (h : GraphObligations remaining12) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition32.2.2.2.1]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete32 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition32
#print axioms Thomson.Graph18.Joined.energy32
#print axioms Thomson.Graph18.Joined.complete32
#print axioms Thomson.Graph18.Joined.rest12
