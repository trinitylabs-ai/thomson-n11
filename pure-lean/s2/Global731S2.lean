import Global731
import S2Join
import S2T24
import Cold4
import S2Paid

namespace Thomson.R731
open Thomson.DelaunayHandoff N11ArchiveKernel
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

/-- Requires only the physical energy and cap conditions. No stationarity,
triangulation, graph label or root distance enters this estimate. -/
theorem physicalS2 (p : Configuration 11) (hs : OnUnitSphere p) (hc : NoCollisions p)
    (he : energy p ≤ comparisonU)
    (cap : ∀ i j : Fin 11, i ≠ j → dot (p i) (p j) ≤ 0.566898) :
    harmonic2 p ≤ 0.1199 := by
  obtain ⟨m,e,h⟩ := Sq.support hs hc he cap
  exact Sq.ceiling h he (Radix.Fan.S2Pay.positive p hs e) (Radix.Cold4.positive p hs e)
    (Sq.t24_pos h)

theorem secondMoment : SecondMoment := by
  intro p hp cap
  exact (physicalS2 p hp.1 hp.2.1 hp.2.2.2 cap).trans (by norm_num)

theorem physicalCuts (p : Configuration 11) (hp : Competitive p)
    (far : ¬ WithinRadius radius p) : SiteCuts p :=
  cut_from_exterior secondMoment p hp far

open ThomsonN11ChartData ThomsonN11Stationarity in
theorem global731S2 (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (unported : Plain nine) (plain : Plain plainLarge) (pricedGraphs : RowGraphs) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global731 ceilings unported plain secondMoment pricedGraphs
end Thomson.R731
#print axioms Thomson.R731.physicalS2
#print axioms Thomson.R731.secondMoment
#print axioms Thomson.R731.physicalCuts
#print axioms Thomson.R731.global731S2
#check Thomson.R731.global731S2
