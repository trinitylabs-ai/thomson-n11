import Link18
import RadiusFinal

/-! The two physical cap hypotheses are discharged here. The root bands, face
support obligations and remaining graph groups are still explicit hypotheses. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Graph18

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_after_caps (bands : RootCover.ExternalBands)
    (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_of_faces19 bands Thomson.Radix.PairPaid.prices Thomson.CapCeil.physical_rows
    h individual small large
end Thomson.Price13

#print axioms Thomson.Price13.global_after_caps
#print axioms Thomson.Graph18.twelve_closed
#print axioms Thomson.Radix.PairPaid.pair_cap
#print axioms Thomson.CapCeil.radius_exists_lt
#check Thomson.Price13.global_after_caps
