import Pack25
import Orbit171
import Mesh191
import Mesh631
import Mesh702

namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def certified29 : Finset ℕ := certified ∪ four
def remaining15 : Finset ℕ := small11 ∪ large4
theorem partition29 : certified29.card = 29 ∧ remaining15.card = 15 ∧
    Disjoint certified29 remaining15 ∧ certified29 ∪ remaining15 = degreeSixIds.toFinset := by
  decide +kernel

/-- All 27 earlier graphs plus two of the original 17 active IDs. -/
theorem archive_delta :
    certified29 = earlierIds.toFinset ∪ {171,964} ∧
    certified29 ∩ activeIds.toFinset = {171,964} ∧
    remaining15 = activeIds.toFinset \ {171,964} := by
  decide +kernel

theorem four_energy (g : ℕ) (hg : g ∈ four) (x : Configuration 11)
    (hc : Registered.Cell g x) : comparisonU < energy x := by
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact Deg.G171.energy171 x hc
  · exact Deg.G191.energy191 x hc
  · exact Deg.G631.energy631 x hc
  · exact Deg.G702.energy702 x hc

/-- The physical registration alone suffices. No distance to the Root occurs. -/
theorem energy29 (g : ℕ) (hg : g ∈ certified29) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_union.mp hg with h|h
  · exact energy25 g h p hc
  · exact four_energy g h p hc

theorem complete29 : GraphObligations certified29 := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy29 g hg p hc)

theorem rest15 (h : GraphObligations remaining15) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition29.2.2.2]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete29 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition29
#print axioms Thomson.Graph18.Joined.four_energy
#print axioms Thomson.Graph18.Joined.complete29
#print axioms Thomson.Graph18.Joined.rest15
#print axioms Thomson.Graph18.Joined.energy29
#print axioms Thomson.Graph18.Joined.archive_delta
