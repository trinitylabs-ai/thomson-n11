import Assemble731
import Join172
import G724G726

/-!
Integration at the smaller radius. This module has no tail-band input.
Each unported graph proof and the independent S₂ ceiling is an explicit
logical obligation. The pure radius window result can supply ceilings.
-/
namespace Thomson.R731
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18.Joined N11ArchiveKernel
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def nine : Finset ℕ := {257,426,486,682,727,853,854,963,1169}
def plainLarge : Finset ℕ := {725,1155}
def withRow : Finset ℕ := {724,726}

theorem partition731 : others = insert 172 nine ∧ majors = plainLarge ∪ withRow ∧
    nine.card = 9 ∧ Disjoint plainLarge withRow ∧ 172 ∉ nine := by decide +kernel

theorem independent31 (g : ℕ) (hg : g ∈ insert 172 certified30)
    (p : Configuration 11) (hc : Registered.Cell g p) : comparisonU < energy p := by
  rcases Finset.mem_insert.mp hg with h|h
  · subst g
    exact energy172 p hc
  exact energy30 g h p hc

/-- No radius hypothesis is required from these graph verifiers. -/
def Plain (s : Finset ℕ) : Prop :=
  ∀ g ∈ s, ∀ p, Competitive p → Registered.Cell g p → False

/-- The independent harmonic certificate is only called in the two relevant graphs. -/
def SecondMoment : Prop :=
  ∀ p, Competitive p → (∀ i j : Fin 11, i ≠ j → Thomson.dot (p i) (p j) ≤ 0.566898) →
    harmonic2 p ≤ 0.119900252590087

def RowGraphs : Prop :=
  ∀ g ∈ withRow, ∀ p, Competitive p → Registered.Cell g p → SiteCuts p → False

theorem orbitIdentity (p : Configuration 11) : refOrbitSquares p = orbitAngleSquares p := by
  rfl

theorem cut_from_exterior (moment : SecondMoment) (p : Configuration 11)
    (hp : Competitive p) (far : ¬ WithinRadius radius p) : SiteCuts p := by
  have small := CapChain.pair_cap_of_stationary Thomson.Radix.PairPaid.prices p
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have cap : ∀ i j : Fin 11, i ≠ j → Thomson.dot (p i) (p j) ≤ 0.566898 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [small i j h]
    · rw [Thomson.dot_comm]; linarith only [small j i h]
  apply paid_both p hp.1 (moment p hp cap) cap
  rw [orbitIdentity]
  exact far

open ThomsonN11ChartData ThomsonN11Stationarity in
theorem global731 (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (unported : Plain nine) (plain : Plain plainLarge)
    (moment : SecondMoment) (pricedGraphs : RowGraphs) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) := by
  apply global_at731 ceilings
  · intro g hg p hp _ hc
    rw [partition731.1] at hg
    rcases Finset.mem_insert.mp hg with h|h
    · subst g
      exact (energy172 p hc).not_ge hp.2.2.2
    exact unported g h p hp hc
  · intro g hg p hp far hc
    rw [partition731.2.1] at hg
    rcases Finset.mem_union.mp hg with h|h
    · exact plain g h p hp hc
    exact pricedGraphs g h p hp hc (cut_from_exterior moment p hp far)
end Thomson.R731

#print axioms Thomson.R731.independent31
#print axioms Thomson.R731.orbitIdentity
#print axioms Thomson.R731.cut_from_exterior
#print axioms Thomson.R731.global731
#check Thomson.R731.global731
