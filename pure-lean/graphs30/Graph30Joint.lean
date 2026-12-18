import ShellJoint
import Pack30

/- The graph proof now supplies 30 of the 44 registered cells directly.
   The last radial band and the 14 cells in remaining14 are hypotheses. -/
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable

theorem after30 (rest : GraphObligations remaining14) :
    GraphObligations remaining32 := by
  intro g hg
  exact rest14 rest g (Finset.mem_sdiff.mp hg).1

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_after30 (tail : RootCover.Band (1170599 / 1600000) (37 / 50))
    (rest : GraphObligations remaining14) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  Assembly.global_if32 (RootCover.bands_of_last731624375 tail)
    Thomson.Radix.PairPaid.prices Thomson.CapCeil.physical_rows (after30 rest)

end Thomson.Graph18.Joined
#print axioms Thomson.PackedShell.Stencil.contiguous731624375
#print axioms Thomson.DelaunayHandoff.RootCover.inner731624375
#print axioms Thomson.DelaunayHandoff.RootCover.bands_of_last731624375
#print axioms Thomson.DelaunayHandoff.RootCover.global_of_exterior731624375
#print axioms Thomson.Price13.checked_prefix731624375
#print axioms Thomson.Price13.global_after_prefix731624375
#print axioms Thomson.Price13.checked_prefix69
#print axioms Thomson.Price13.bands_of_tail69
#print axioms Thomson.Price13.global_after_prefix69
#print axioms Thomson.Graph18.Joined.partition30
#print axioms Thomson.Graph18.Joined.energy30
#print axioms Thomson.Graph18.Joined.complete30
#print axioms Thomson.Graph18.Joined.rest14
#print axioms Thomson.Graph18.Fan530.fourteen_closed
#print axioms Thomson.Graph18.Joined.after30
#print axioms Thomson.Graph18.Joined.global_after30
#check Thomson.Graph18.Joined.global_after30
