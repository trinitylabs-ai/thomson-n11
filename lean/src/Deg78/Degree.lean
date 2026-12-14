import Deg78.Final8
import Deg78.Final7
import census_bridge.RadiusAttained
import PhysicalRootHandoff

/-! # Maximal degree at most six for competitive exterior configurations (Claude, 2026-12-11)

`degree_le_six` proves inside the Lean kernel the statement that `ExteriorInputs.degree` used to take as an
external receipt: in a triangulation of a competitive configuration every vertex has at most six neighbours.
* degrees 9 and 10: `Thomson.Degree9.degree_le_eight` (link angles against the pair cap and covering radius);
* degree 8: `Thomson.Exact8S.no_degree_eight`; degree 7: `Thomson.Exact7S.no_degree_seven` (exact star
  certificates: a vertex of degree 8 or 7 forces energy above `comparisonU`).
The pair cap and the covering radius come from the `caps` and `ceilings` receipts, exactly as in Track B. -/

namespace Thomson.Degree78

open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang

theorem degree_le_six (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU) :
    ∀ p fs, Competitive p → ¬ WithinRadius (37 / 50) p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6 := by
  intro p fs hc _ ht hm i
  obtain ⟨hs, hn, st, he⟩ := hc
  have hcap := CapChain.pair_cap_of_stationary caps p hs hn st he
  obtain ⟨r, hr, hR⟩ := CoveringRadius.finite_radius_for_competitor caps ceilings p hs hn st he
  have hcapLe : ∀ j k : Fin 11, j < k → Thomson.dot (p j) (p k) ≤ 5667263 / 10000000 :=
    fun j k h => (hcap j k h).le
  have hcap9 : ∀ j k : Fin 11, j ≠ k → Thomson.dot (p j) (p k) ≤ 283449 / 500000 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · linarith [hcap j k h]
    · rw [Thomson.dot_comm]; linarith [hcap k j h]
  have hU : comparisonU = 40596450508190617 / 1000000000000000 := by norm_num [comparisonU]
  have hE : Thomson.energy p ≤ 40596450508190617 / 1000000000000000 := he.trans_eq hU
  have h9 := Thomson.Degree9.degree_le_eight hs hm ht hcap9 hr hR i
  have h8 := Thomson.Exact8S.no_degree_eight hs hn hm ht hcapLe hr hR hE i
  have h7 := Thomson.Exact7S.no_degree_seven hs hn hm ht hcapLe hr hR hE i
  omega

end Thomson.Degree78

#print axioms Thomson.Degree78.degree_le_six
