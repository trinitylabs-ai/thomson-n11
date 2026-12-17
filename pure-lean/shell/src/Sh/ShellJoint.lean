import Joint
import SideRootInterval731

/- The two closed intervals meet at 1170599/1600000. The last band and the
   graph inputs below remain hypotheses of the global implication. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Graph18
open RootCover

theorem checked_prefix731624375 : Band (1 / 10 ^ 4) (1170599 / 1600000) :=
  Thomson.PackedShell.Stencil.contiguous731624375

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_after_prefix731624375 (tail : Band (1170599 / 1600000) (37 / 50))
    (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_after_caps (RootCover.bands_of_last731624375 tail) h individual small large

/- Preserve the previous public interface by restriction of the new interval. -/
theorem checked_prefix69 : Band (1 / 10 ^ 4) (69 / 100) :=
  band_mono checked_prefix731624375 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bands_of_tail69 (tail : Band (69 / 100) (37 / 50)) : RootCover.ExternalBands :=
  RootCover.bands_of_last731624375
    (band_mono tail (by norm_num) (by norm_num) (by norm_num) (by norm_num))

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_after_prefix69 (tail : Band (69 / 100) (37 / 50))
    (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_after_caps (bands_of_tail69 tail) h individual small large
end Thomson.Price13

#print axioms Thomson.PackedShell.Stencil.contiguous731624375
#print axioms Thomson.DelaunayHandoff.RootCover.inner731624375
#print axioms Thomson.DelaunayHandoff.RootCover.bands_of_last731624375
#print axioms Thomson.DelaunayHandoff.RootCover.global_of_exterior731624375
#print axioms Thomson.Price13.checked_prefix731624375
#print axioms Thomson.Price13.global_after_prefix731624375
#print axioms Thomson.Price13.checked_prefix69
#print axioms Thomson.Price13.bands_of_tail69
#print axioms Thomson.Price13.global_after_prefix69
#check Thomson.Price13.global_after_prefix731624375
