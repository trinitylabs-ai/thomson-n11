import CapCeil.Ceilings
import census_bridge.RadiusAttained
import PairOnly

namespace Thomson.CapCeil

theorem radius_lt (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hc : Thomson.NoCollisions p)
    (st : Thomson.Stationary p) (hu : Thomson.energy p ≤ Thomson.DelaunayHandoff.comparisonU)
    (hr : Thomson.CoveringRadius.HasRadius p r) : r < (103 / 2 : ℝ) :=
  Thomson.CoveringRadius.competitive_radius Thomson.Radix.PairPaid.prices physical_rows p hu hs hc st hr

theorem radius_exists_lt (p : Thomson.Configuration 11)
    (hs : Thomson.OnUnitSphere p) (hc : Thomson.NoCollisions p)
    (st : Thomson.Stationary p) (hu : Thomson.energy p ≤ Thomson.DelaunayHandoff.comparisonU) :
    ∃ r : ℝ, Thomson.CoveringRadius.HasRadius p r ∧ r < (103 / 2 : ℝ) :=
  Thomson.CoveringRadius.finite_radius_for_competitor Thomson.Radix.PairPaid.prices physical_rows p hs hc st hu

end Thomson.CapCeil
#print axioms Thomson.CapW0.w0_row
#print axioms Thomson.CapW1.w1_row
#print axioms Thomson.CapW2.w2_row
#print axioms Thomson.CapW3.w3_row
#print axioms Thomson.CapW4.w4_row
#print axioms Thomson.CapW5.w5_row
#print axioms Thomson.CapW6.w6_row
#print axioms Thomson.CapW7.w7_row
#print axioms Thomson.Cap55.w8_row
#print axioms Thomson.CapCeil.physical_rows
#print axioms Thomson.Radix.PairPaid.prices
#print axioms Thomson.Radix.PairPaid.pair_cap
#print axioms Thomson.CapCeil.radius_lt
#print axioms Thomson.CapCeil.radius_exists_lt
#check Thomson.CapCeil.radius_lt
#check Thomson.CapCeil.radius_exists_lt
