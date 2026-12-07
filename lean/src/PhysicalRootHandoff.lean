import GlobalHandoff
import ArchiveRoot
import N11RootEnergy
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel
noncomputable section

def comparisonU : ℝ := 40596450508190617 / 10 ^ 15
def physicalCoreRadius : ℝ := 498999999999 / 10 ^ 15
def PhysicalCore (y : Configuration 11) : Prop :=
  sInf (orbitAngleSquares y) ≤ physicalCoreRadius ^ 2

/-- All fields describe the same chart parameter. The orbit used for the core
is that of the normalized archive coordinates in ArchiveRoot. -/
structure PhysicalRootFacts (z : Parameters) : Prop where
  tiny : z ∈ N11Root.cube N11Root.rT
  gradient : ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0
  sphere : OnUnitSphere (configuration z)
  separated : NoCollisions (configuration z)
  stationary : Stationary (configuration z)
  energy_lower : (40596450508190605 : ℝ) / 10 ^ 15 ≤ energy (configuration z)
  energy_upper : energy (configuration z) ≤ (40596450508190606 : ℝ) / 10 ^ 15
  comparison : energy (configuration z) ≤ comparisonU
  core : ∀ y : Configuration 11, OnUnitSphere y → PhysicalCore y →
    energy (configuration z) ≤ energy y

/-- The local existence theorem supplies z exactly once. Both energy
endpoints follow by evaluating energy_tiny at that identical z. -/
theorem exists_physical_root_core :
    ∃ z : Parameters, PhysicalRootFacts z := by
  obtain ⟨z,hz,hg,hs,hn,hst,hcore⟩ := N11ArchiveKernel.physical_root_core
  obtain ⟨hl,hu⟩ := N11Root.energy_tiny hz
  have hlow : (40596450508190605 : ℝ) / 10 ^ 15 ≤ energy (configuration z) :=
    le_trans (by norm_num [N11Root.energyLo, IJet.S]) hl
  have hupp : energy (configuration z) ≤ (40596450508190606 : ℝ) / 10 ^ 15 :=
    le_trans hu (by norm_num [N11Root.energyHi, IJet.S])
  exact ⟨z, hz, hg, hs, hn, hst, hlow, hupp,
    hupp.trans (by norm_num [comparisonU]), hcore⟩

def Competitive (p : Configuration 11) : Prop :=
  OnUnitSphere p ∧ NoCollisions p ∧ Stationary p ∧ energy p ≤ comparisonU

def Outside (Inside : Configuration 11 → Prop) (p : Configuration 11) : Prop :=
  ¬ (PhysicalCore p ∨ Inside p)

def InnerAnnulus (Inside : Configuration 11 → Prop) (p : Configuration 11) : Prop :=
  ¬ PhysicalCore p ∧ Inside p

def OutsideExcluded (Inside : Configuration 11 → Prop) : Prop :=
  ∀ p, Competitive p → Outside Inside p → False

def InnerCompared (Inside : Configuration 11 → Prop) (z : Parameters) : Prop :=
  ∀ p, Competitive p → InnerAnnulus Inside p → energy (configuration z) ≤ energy p

/-- These four components are obligations on the exterior only. The core and
annulus do not need this Delaunay classification or its pair cap. -/
structure OutsideCensus (Inside Cap : Configuration 11 → Prop)
    (Cell : ℕ → Configuration 11 → Prop) : Prop where
  cap : ∀ p, Competitive p → Outside Inside p → Cap p
  place : ∀ p, Competitive p → Outside Inside p → Cap p → ∃ g ∈ degreeSixIds.toFinset, Cell g p
  main : ∀ g ∈ activeIds.toFinset, ∀ p, Competitive p → Outside Inside p → Cap p → Cell g p → False
  previous : ∀ g ∈ earlierIds.toFinset, ∀ p, Competitive p → Outside Inside p → Cap p → Cell g p → False

/-- The actual 17/27 census handoff, using the same fixed root for both
the core theorem and the annulus comparison. -/
theorem global_fixed_with_census {z : Parameters} (w : PhysicalRootFacts z)
    {Inside Cap : Configuration 11 → Prop} {Cell : ℕ → Configuration 11 → Prop}
    (out : OutsideCensus Inside Cap Cell) (annulus : InnerCompared Inside z) :
    IsGlobalMinimum (configuration z) := by
  classical
  let covered : Configuration 11 → Prop := fun p => PhysicalCore p ∨ Inside p
  refine global_of_external_physical (configuration z) comparisonU covered
    (fun p => covered p ∨ Cap p) Cell w.sphere w.separated w.comparison ?_ ?_ ?_ ?_ ?_
  · intro p hs hn st he
    by_cases h : covered p
    · exact Or.inl h
    · exact Or.inr (out.cap p ⟨hs,hn,st,he⟩ h)
  · intro p hs hn st he hc hout
    exact out.place p ⟨hs,hn,st,he⟩ hout (hc.resolve_left hout)
  · intro p hs hn st he _ hin
    by_cases hc : PhysicalCore p
    · exact w.core p hs hc
    · exact annulus p ⟨hs,hn,st,he⟩ ⟨hc,hin.resolve_left hc⟩
  · intro g hg p hs hn st he hc hout hp
    exact out.main g hg p ⟨hs,hn,st,he⟩ hout (hc.resolve_left hout) hp
  · intro g hg p hs hn st he hc hout hp
    exact out.previous g hg p ⟨hs,hn,st,he⟩ hout (hc.resolve_left hout) hp

/-- An exterior which has already been ruled out can be supplied directly.
The census version above is available when the graph cells are worked on separately. -/
theorem global_fixed_from_two_domains {z : Parameters} (w : PhysicalRootFacts z)
    {Inside : Configuration 11 → Prop}
    (out : OutsideExcluded Inside) (annulus : InnerCompared Inside z) :
    IsGlobalMinimum (configuration z) := by
  let doneExterior : OutsideCensus Inside (fun _ => True) (fun _ _ => False) :=
    { cap := fun _ _ _ => trivial
      place := fun p hp ho _ => (out p hp ho).elim
      main := fun _ _ _ _ _ _ hx => hx
      previous := fun _ _ _ _ _ _ hx => hx }
  exact global_fixed_with_census w doneExterior annulus

/-- z is fixed before either remaining premise is supplied and before the
user selects the outer radius or any other predicate for the inner region. -/
theorem exists_one_root_with_two_remaining_domains :
    ∃ z : Parameters, PhysicalRootFacts z ∧
      ∀ Inside : Configuration 11 → Prop, OutsideExcluded Inside →
        InnerCompared Inside z → IsGlobalMinimum (configuration z) := by
  obtain ⟨z,w⟩ := exists_physical_root_core
  exact ⟨z,w,fun _ h₁ h₂ => global_fixed_from_two_domains w h₁ h₂⟩

/-- Two root-independent remaining inputs suffice when annular certificates
compare directly with the fixed rational U. No root is an input to this theorem. -/
theorem global_of_outside_and_inner_annulus (Inside : Configuration 11 → Prop)
    (outside : OutsideExcluded Inside)
    (annulus : ∀ p, Competitive p → InnerAnnulus Inside p → comparisonU ≤ energy p) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) := by
  obtain ⟨z,w,h⟩ := exists_one_root_with_two_remaining_domains
  exact ⟨z,w,h Inside outside (fun p hp hin => w.comparison.trans (annulus p hp hin))⟩

/-- Choose the physical inner region by the archive's quotient squared distance.
The core boundary belongs to the proved core and the outer boundary belongs to the annulus. -/
def WithinRadius (r : ℝ) (p : Configuration 11) : Prop :=
  sInf (orbitAngleSquares p) ≤ r ^ 2

theorem inner_annulus_at_radius (r : ℝ) (p : Configuration 11) :
    InnerAnnulus (WithinRadius r) p ↔
      physicalCoreRadius ^ 2 < sInf (orbitAngleSquares p) ∧ sInf (orbitAngleSquares p) ≤ r ^ 2 := by
  simp only [InnerAnnulus, PhysicalCore, WithinRadius, not_le]

end
end Thomson.DelaunayHandoff

namespace Thomson.DelaunayHandoff.FiniteFan
noncomputable section

/-- Closing the phase list by one turn keeps cyclic adjacency explicit. -/
def phase (n : ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ := if i < n then t i else t 0 + 2 * Real.pi
def nextRay (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

private theorem sum_gaps (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Finite planar tangent rays in a specified cyclic order, with every
successive gap in [0,pi]. The unsigned principal angles sum to a full turn.
The existence and incidence of such a fan at a physical hull vertex is a
separate geometric obligation. -/
theorem cyclic_principal_angles (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ)
    (hgap : ∀ i < n, phase n t (i+1) - phase n t i ∈ Set.Icc 0 Real.pi) :
    (∑ i ∈ Finset.range n,
      Real.arccos (Real.cos (t i) * Real.cos (t (nextRay n i)) +
                   Real.sin (t i) * Real.sin (t (nextRay n i)))) = 2 * Real.pi := by
  calc
    _ = ∑ i ∈ Finset.range n, (phase n t (i+1) - phase n t i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i < n := Finset.mem_range.mp hi
      have c : Real.cos (phase n t (i+1)) = Real.cos (t (nextRay n i)) := by
        by_cases x : i+1 < n <;> simp [phase, nextRay, x, Real.cos_add_two_pi]
      have s : Real.sin (phase n t (i+1)) = Real.sin (t (nextRay n i)) := by
        by_cases x : i+1 < n <;> simp [phase, nextRay, x, Real.sin_add_two_pi]
      have hcur : phase n t i = t i := if_pos h
      have hcos : Real.cos (phase n t (i+1) - phase n t i) =
          Real.cos (t i) * Real.cos (t (nextRay n i)) +
          Real.sin (t i) * Real.sin (t (nextRay n i)) := by
        rw [Real.cos_sub,c,s,hcur]
        ring
      rw [← hcos]
      exact Real.arccos_cos (hgap i h).1 (hgap i h).2
    _ = phase n t n - phase n t 0 := sum_gaps n (phase n t)
    _ = _ := by simp [phase,hn]

/-- The same sum for supplied cosines, once they have been identified with
the dot products of adjacent tangent rays in a common orthonormal plane. -/
theorem incident_principal_sum_of_coordinates (n : ℕ) (hn : 0 < n)
    (t c : ℕ → ℝ)
    (hgap : ∀ i < n, phase n t (i+1) - phase n t i ∈ Set.Icc 0 Real.pi)
    (hdot : ∀ i < n, c i =
      Real.cos (t i) * Real.cos (t (nextRay n i)) + Real.sin (t i) * Real.sin (t (nextRay n i))) :
    (∑ i ∈ Finset.range n, Real.arccos (c i)) = 2 * Real.pi := by
  calc
    _ = ∑ i ∈ Finset.range n, Real.arccos (Real.cos (t i) * Real.cos (t (nextRay n i)) +
        Real.sin (t i) * Real.sin (t (nextRay n i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg Real.arccos (hdot i (Finset.mem_range.mp hi))
    _ = _ := cyclic_principal_angles n hn t hgap

end
end Thomson.DelaunayHandoff.FiniteFan

#print axioms Thomson.DelaunayHandoff.exists_physical_root_core
#print axioms Thomson.DelaunayHandoff.global_fixed_with_census
#print axioms Thomson.DelaunayHandoff.exists_one_root_with_two_remaining_domains
#print axioms Thomson.DelaunayHandoff.global_of_outside_and_inner_annulus
#print axioms Thomson.DelaunayHandoff.inner_annulus_at_radius
#print axioms Thomson.DelaunayHandoff.FiniteFan.cyclic_principal_angles
#print axioms Thomson.DelaunayHandoff.FiniteFan.incident_principal_sum_of_coordinates
