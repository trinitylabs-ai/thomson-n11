import Close530
import Close265
import Close99
import GroupA
import GroupB
import Close266
import Close610
import Close100
import Close634

namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Fan530
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def certified : Finset ℕ := geom14 ∪ nextEleven
theorem exact_list : nextEleven = {99,100,127,265,266,269,272,460,610,634,964} := by
  decide +kernel
theorem partition : certified.card = 25 ∧ remaining19.card = 19 ∧
    Disjoint certified remaining19 ∧ certified ∪ remaining19 = degreeSixIds.toFinset := by
  decide +kernel

theorem priced (g : ℕ) (hg : g ∈ nextEleven) (x : Configuration 11) (hc : Registered.Cell g x) :
    comparisonU < energy x := by
  rw [exact_list] at hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact G99.energy99 x hc
  · exact G100.energy100 x hc
  · exact G127.energy127 x hc
  · exact G265.energy265 x hc
  · exact G266.energy266 x hc
  · exact G269.energy269 x hc
  · exact G272.energy272 x hc
  · exact G460.energy460 x hc
  · exact G610.energy610 x hc
  · exact G634.energy634 x hc
  · exact G964.energy964 x hc

/-- No Root chart or stationarity assumption is used here. -/
theorem energy25 (g : ℕ) (hg : g ∈ certified) (p : Configuration 11)
    (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_union.mp hg with h|h
  · exact (fourteen_closed g h p hc).elim
  · exact priced g h p hc

theorem complete25 : GraphObligations certified := by
  intro g hg p hp _ hc
  exact not_lt_of_ge hp.2.2.2 (energy25 g hg p hc)

theorem rest19 (h : GraphObligations remaining19) : GraphObligations degreeSixIds.toFinset := by
  rw [← partition.2.2.2]
  intro g hg p hp he hc
  rcases Finset.mem_union.mp hg with ha|hb
  · exact complete25 g ha p hp he hc
  · exact h g hb p hp he hc
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.partition
#print axioms Thomson.Graph18.Joined.priced
#print axioms Thomson.Graph18.Joined.complete25
#print axioms Thomson.Graph18.Joined.rest19
#print axioms Thomson.Graph18.Joined.energy25
