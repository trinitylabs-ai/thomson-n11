import Joint
import SidePrefix69

/- The remaining root interval is a hypothesis. The two closed bands share 69/100. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Graph18
open Thomson.PackedShell.Stencil RootCover

theorem checked_prefix69 : Band (1 / 10 ^ 4) (69 / 100) :=
  Thomson.PackedShell.Stencil.contiguous69

theorem bands_of_tail69 (tail : Band (69 / 100) (37 / 50)) : RootCover.ExternalBands where
  early := Thomson.EarlyJet.Kro.Joint.early
  noLocalizer := IntervalPool.bandSide32
  nearestCopy := bandSide42
  annuli := bandSide45
  registered := registeredThrough69
  november := band_mono tail (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  bridge := band_mono tail (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  last := band_mono tail (by norm_num) (by norm_num) (by norm_num) (by norm_num)

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_after_prefix69 (tail : Band (69 / 100) (37 / 50))
    (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_after_caps (bands_of_tail69 tail) h individual small large
end Thomson.Price13

#print axioms Thomson.Price13.checked_prefix69
#print axioms Thomson.Price13.bands_of_tail69
#print axioms Thomson.Price13.global_after_prefix69
#check Thomson.Price13.global_after_prefix69
