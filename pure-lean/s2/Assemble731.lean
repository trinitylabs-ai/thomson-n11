import Pack30
import PairOnly
import SideRootInterval731
import census_bridge.triangulation.Integration
import Deg78.Degree
/- Degree78.degree_le_six accepted a distance hypothesis and discarded it.
   This derivation uses only the physical cap, radius and triangulation. -/
namespace Thomson.Degree78

open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang

theorem degree_le_six_any_radius (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU) :
    ∀ p fs, Competitive p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6 := by
  intro p fs hc ht hm i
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
namespace Thomson.R731
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang
open Thomson.Graph18.Joined
noncomputable section
def radius : ℝ := 1170599/1600000
def majors : Finset ℕ := {724,725,726,1155}
def others : Finset ℕ := {172,257,426,486,682,727,853,854,963,1169}
theorem labels : remaining14 = others ∪ majors ∧ others.card = 10 ∧
    Disjoint others majors ∧ (certified30 ∪ others).card = 40 := by
  rw [partition30.2.2.2.2]
  decide +kernel

def ExcludeAt (gs : Finset ℕ) : Prop :=
  ∀ g ∈ gs, ∀ p, Competitive p → ¬ WithinRadius radius p → Registered.Cell g p → False

theorem no_radius30 (g : ℕ) (hg : g ∈ certified30) (p : Configuration 11)
    (hp : Competitive p) (hc : Registered.Cell g p) : False :=
  (energy30 g hg p hc).not_ge hp.2.2.2

theorem exterior (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (ten : ExcludeAt others) (four : ExcludeAt majors) :
    OutsideExcluded (WithinRadius radius) := by
  intro p hp hout
  have far : ¬ WithinRadius radius p := fun x => hout (.inr x)
  obtain ⟨hs, hn, st, he⟩ := id hp
  obtain ⟨g,hg,hcell⟩ := registered_geom_verified (Inside := WithinRadius radius)
    (Cap := fun _ => True) Thomson.Radix.PairPaid.prices ceilings
    (fun p fs hc _ _ ht hm =>
      Thomson.Degree78.degree_le_six_any_radius Thomson.Radix.PairPaid.prices ceilings p fs hc ht hm)
    p hs hn st he trivial far
  rw [← partition30.2.2.2.1, labels.1] at hg
  rcases Finset.mem_union.mp hg with h|h
  · exact no_radius30 g h p hp hcell
  rcases Finset.mem_union.mp h with h|h
  · exact ten g h p hp far hcell
  exact four g h p hp far hcell

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_at731 (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (ten : ExcludeAt others) (four : ExcludeAt majors) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  RootCover.global_of_exterior731624375 (exterior ceilings ten four)
end
end Thomson.R731
#print axioms Thomson.R731.global_at731
#print axioms Thomson.R731.no_radius30
#print axioms Thomson.Degree78.degree_le_six_any_radius
#check Thomson.R731.global_at731
