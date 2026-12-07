import HybridRoot
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff

/-- The archived 44 degree-at-most-six labels in the project's one fixed census order. -/
def degreeSixIds : List ℕ := [0, 18, 20, 45, 78, 79, 99, 100, 101, 126, 127, 171, 172, 191, 257, 259, 260, 265, 266, 269, 271, 272, 426, 438, 460, 486, 530, 610, 631, 634, 682, 702, 724, 725, 726, 727, 853, 854, 962, 963, 964, 966, 1155, 1169]
def activeIds : List ℕ := [171, 172, 257, 426, 438, 486, 682, 724, 725, 726, 727, 853, 854, 963, 964, 1155, 1169]
def earlierIds : List ℕ := [0, 18, 20, 45, 78, 79, 99, 100, 101, 126, 127, 191, 259, 260, 265, 266, 269, 271, 272, 460, 530, 610, 631, 634, 702, 962, 966]

theorem census_partition : degreeSixIds.toFinset = activeIds.toFinset ∪ earlierIds.toFinset := by decide
theorem census_disjoint : Disjoint activeIds.toFinset earlierIds.toFinset := by decide
theorem census_counts : degreeSixIds.toFinset.card = 44 ∧ activeIds.toFinset.card = 17 ∧ earlierIds.toFinset.card = 27 := by decide

/-- The graph datum has the explicit 44-label namespace of the archive. Physical
catalog completeness, energy rows and root registration are external premises.
This implication alone makes no unconditional assertion about the N=11 minimum. -/
theorem global_of_external_physical (root : Configuration 11) (U : ℝ)
    (Inside Cap : Configuration 11 → Prop) (Cell : ℕ → Configuration 11 → Prop)
    (hr : OnUnitSphere root) (hn : NoCollisions root) (hu : energy root ≤ U)
    (cap : ∀ p, OnUnitSphere p → NoCollisions p → Stationary p → energy p ≤ U → Cap p)
    (geom : ∀ p, OnUnitSphere p → NoCollisions p → Stationary p → energy p ≤ U → Cap p →
      ¬ Inside p → ∃ g ∈ degreeSixIds.toFinset, Cell g p)
    (inner : ∀ p, OnUnitSphere p → NoCollisions p → Stationary p → energy p ≤ U → Cap p →
      Inside p → energy root ≤ energy p)
    (main : ∀ g ∈ activeIds.toFinset, ∀ p, OnUnitSphere p → NoCollisions p → Stationary p →
      energy p ≤ U → Cap p → ¬ Inside p → Cell g p → False)
    (previous : ∀ g ∈ earlierIds.toFinset, ∀ p, OnUnitSphere p → NoCollisions p → Stationary p →
      energy p ≤ U → Cap p → ¬ Inside p → Cell g p → False) : IsGlobalMinimum root := by
  refine ⟨hr, hn, ?_⟩
  obtain ⟨p, hs, hc, hmin⟩ := exists_admissible_minimizer root hr hn
  have st := minimizer_stationary p hs hc hmin
  have eu := (hmin root hr hn).trans hu
  have cp := cap p hs hc st eu
  have hin : Inside p := by
    by_contra h
    obtain ⟨g,hg,hp⟩ := geom p hs hc st eu cp h
    rw [census_partition] at hg
    rcases Finset.mem_union.mp hg with ha|he
    · exact main g ha p hs hc st eu cp h hp
    · exact previous g he p hs hc st eu cp h hp
  exact fun q hq hnc => (inner p hs hc st eu cp hin).trans (hmin q hq hnc)

#print axioms census_partition
#print axioms census_disjoint
#print axioms census_counts
#print axioms global_of_external_physical
end Thomson.DelaunayHandoff
