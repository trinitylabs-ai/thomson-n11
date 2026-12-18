import N11Challenge
import Global731Pack40
import GlobalAssemblyTriangulated

/-!
Reduction of the full equality case to exactly the same four graph
obligations as Pack40. No additional energy or radius data are inputs.
-/
namespace Thomson.R731
open Thomson.DelaunayHandoff Thomson.Graph18.Joined N11ArchiveKernel
open Thomson.N11Challenge
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Every competitive configuration is within the checked closed radius.
The reduction uses only registered cells, the second moment and the two
outstanding groups. It never assumes uniqueness or optimality. -/
theorem competitiveInside40 (large : Plain plainLarge) (priced : RowsFor withRow)
    (p : Configuration 11) (hp : Competitive p) : WithinRadius radius p := by
  have ten : ExcludeAt others := by
    have sub : others ⊆ certified40 := by decide +kernel
    intro g hg q hq _ hc
    exact (energy40 g (sub hg) q hc).not_ge hq.2.2.2
  have four : ExcludeAt majors := by
    intro g hg q hq far hc
    rw [partition731.2.1] at hg
    rcases Finset.mem_union.mp hg with h | h
    · exact large g h q hq hc
    · exact priced g h q hq hc (physicalCuts q hq far)
  by_contra far
  apply exterior Thomson.CapCeil.physical_rows ten four p hp
  intro h
  rcases h with core | inside
  · have hr : physicalCoreRadius ^ 2 ≤ radius ^ 2 := by
      norm_num [physicalCoreRadius, radius]
    exact far (le_trans core hr)
  · exact far inside

/-- The old assembly asks about a closed band through 37/50. Its lower
endpoint is the checked radius. On competitive inputs the new bound forces
equality there, and the existing closed shell already includes this endpoint. -/
theorem uniquenessInputs40 (large : Plain plainLarge) (priced : RowsFor withRow) :
    RootCover.ExternalBands ∧ Assembly.ExteriorReceipts := by
  have inside := competitiveInside40 large priced
  refine ⟨RootCover.bands_of_last731624375 ?_, ⟨Thomson.Radix.PairPaid.prices, ?_⟩⟩
  · intro p hp lo _
    have h : (1 / 10 ^ 4 : ℝ) ^ 2 ≤ (1170599 / 1600000 : ℝ) ^ 2 := by norm_num
    exact Thomson.PackedShell.Stencil.contiguous731624375 p hp (h.trans lo) (inside p hp)
  · intro _ _ p hp far _
    have h : radius ^ 2 ≤ (37 / 50 : ℝ) ^ 2 := by norm_num [radius]
    exact far (le_trans (inside p hp) h)

end Thomson.R731

namespace Thomson.N11Challenge
open Thomson.DelaunayHandoff ThomsonN11ChartData Thomson.R731
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Chart isolation is independent of all four graph obligations. -/
theorem parameter_exists_unique : ParameterExistsUnique := by
  obtain ⟨z, w⟩ := exists_physical_root_core
  exact ⟨z, ⟨w.tiny, w.gradient⟩, fun y hy => N11Root.root_eq hy.1 hy.2 w.tiny w.gradient⟩

theorem candidate_admissible (z : Parameters) (hz : IsCandidate z) :
    OnUnitSphere (configuration z) ∧ NoCollisions (configuration z) := by
  obtain ⟨y, w⟩ := exists_physical_root_core
  rw [N11Root.root_eq hz.1 hz.2 w.tiny w.gradient]
  exact ⟨w.sphere, w.separated⟩

theorem global_optimality40 (large : Plain plainLarge) (priced : RowsFor withRow) :
    GlobalOptimality := by
  obtain ⟨y, w, hmin⟩ := global731Pack40 large priced
  intro z hz
  rw [N11Root.root_eq hz.1 hz.2 w.tiny w.gradient]
  exact hmin

theorem global_uniqueness40 (large : Plain plainLarge) (priced : RowsFor withRow) :
    GlobalUniqueness := by
  obtain ⟨bands, ext⟩ := uniquenessInputs40 large priced
  obtain ⟨_, roots⟩ := Assembly.global_unique_for_unique_root_from_receipts bands ext
  intro z hz p hs hn
  obtain ⟨hmin, classify⟩ := roots z hz.1 hz.2
  constructor
  · intro heq
    apply classify p
    refine ⟨hs, hn, ?_⟩
    intro q hsq hnq
    exact heq.le.trans (hmin.2.2 q hsq hnq)
  · rintro ⟨σ, B, hB, hrot⟩
    rw [← hrot, energy_rotate B hB, energy_reindex]

/-- Conditional only on G725 and G1155, and on the two exclusions using
SiteCuts for G724 and G726. -/
theorem thomson_eleven_complete40 (large : Plain plainLarge) (priced : RowsFor withRow) :
    CompleteTarget :=
  ⟨parameter_exists_unique, global_optimality40 large priced, global_uniqueness40 large priced⟩

end Thomson.N11Challenge

#print axioms Thomson.PackedShell.Stencil.contiguous731624375
#print axioms Thomson.DelaunayHandoff.RootCover.inner731624375
#print axioms Thomson.DelaunayHandoff.RootCover.bands_of_last731624375
#print axioms Thomson.DelaunayHandoff.RootCover.global_of_exterior731624375
#print axioms Thomson.Price13.checked_prefix731624375
#print axioms Thomson.Price13.global_after_prefix731624375
#print axioms Thomson.Price13.checked_prefix69
#print axioms Thomson.Price13.bands_of_tail69
#print axioms Thomson.Price13.global_after_prefix69
#print axioms Thomson.Graph18.Joined.partition30
#print axioms Thomson.Graph18.Joined.energy30
#print axioms Thomson.Graph18.Joined.complete30
#print axioms Thomson.Graph18.Joined.rest14
#print axioms Thomson.Graph18.Fan530.fourteen_closed
#print axioms Thomson.Graph18.Joined.after30
#print axioms Thomson.Graph18.Joined.global_after30
#print axioms Thomson.CapCeil.physical_rows
#print axioms Thomson.Graph18.Joined.energy172
#print axioms Thomson.R731.independent31
#print axioms Thomson.R731.physicalS2
#print axioms Thomson.R731.secondMoment
#print axioms Thomson.R731.physicalCuts
#print axioms Thomson.R731.global731S2
#print axioms Thomson.R731.global731Pure
#print axioms Thomson.R731.afterVerified
#print axioms Thomson.Graph18.Joined.energy486
#print axioms Thomson.Graph18.Joined.partition32
#print axioms Thomson.Graph18.Joined.energy32
#print axioms Thomson.Graph18.Joined.complete32
#print axioms Thomson.Graph18.Joined.rest12
#print axioms Thomson.R731.remainingPack32
#print axioms Thomson.R731.global731Pack32
#print axioms Thomson.Graph18.Joined.energy257
#print axioms Thomson.Graph18.Joined.partition33
#print axioms Thomson.Graph18.Joined.energy33
#print axioms Thomson.Graph18.Joined.complete33
#print axioms Thomson.Graph18.Joined.rest11
#print axioms Thomson.R731.remainingPack33
#print axioms Thomson.R731.global731Pack33
#print axioms Thomson.Graph18.Joined.energy963
#print axioms Thomson.Graph18.Joined.partition34
#print axioms Thomson.Graph18.Joined.energy34
#print axioms Thomson.Graph18.Joined.complete34
#print axioms Thomson.Graph18.Joined.rest10
#print axioms Thomson.R731.remainingPack34
#print axioms Thomson.R731.global731Pack34
#print axioms Thomson.Graph18.Joined.energy854
#print axioms Thomson.Graph18.Joined.partition35
#print axioms Thomson.Graph18.Joined.energy35
#print axioms Thomson.Graph18.Joined.complete35
#print axioms Thomson.Graph18.Joined.rest9
#print axioms Thomson.R731.remainingPack35
#print axioms Thomson.R731.global731Pack35
#print axioms Thomson.Graph18.Joined.energy853
#print axioms Thomson.Graph18.Joined.partition36
#print axioms Thomson.Graph18.Joined.energy36
#print axioms Thomson.Graph18.Joined.complete36
#print axioms Thomson.Graph18.Joined.rest8
#print axioms Thomson.R731.remainingPack36
#print axioms Thomson.R731.global731Pack36
#print axioms Thomson.Graph18.Joined.energy1169
#print axioms Thomson.Graph18.Joined.partition37
#print axioms Thomson.Graph18.Joined.energy37
#print axioms Thomson.Graph18.Joined.complete37
#print axioms Thomson.Graph18.Joined.rest7
#print axioms Thomson.R731.remainingPack37
#print axioms Thomson.R731.global731Pack37
#print axioms Thomson.Graph18.Joined.energy727
#print axioms Thomson.Graph18.Joined.partition38
#print axioms Thomson.Graph18.Joined.energy38
#print axioms Thomson.Graph18.Joined.complete38
#print axioms Thomson.Graph18.Joined.rest6
#print axioms Thomson.R731.remainingPack38
#print axioms Thomson.R731.global731Pack38
#print axioms Thomson.Graph18.Joined.energy682
#print axioms Thomson.Graph18.Joined.partition39
#print axioms Thomson.Graph18.Joined.energy39
#print axioms Thomson.Graph18.Joined.complete39
#print axioms Thomson.Graph18.Joined.rest5
#print axioms Thomson.R731.remainingPack39
#print axioms Thomson.R731.global731Pack39
#print axioms Thomson.Graph18.Joined.energy426
#print axioms Thomson.Graph18.Joined.partition40
#print axioms Thomson.Graph18.Joined.energy40
#print axioms Thomson.Graph18.Joined.complete40
#print axioms Thomson.Graph18.Joined.rest4
#print axioms Thomson.R731.remainingPack40
#print axioms Thomson.R731.global731Pack40
#print axioms Thomson.DelaunayHandoff.Assembly.global_unique_for_unique_root_from_receipts
#print axioms Thomson.R731.competitiveInside40
#print axioms Thomson.R731.uniquenessInputs40
#print axioms Thomson.N11Challenge.parameter_exists_unique
#print axioms Thomson.N11Challenge.candidate_admissible
#print axioms Thomson.N11Challenge.global_optimality40
#print axioms Thomson.N11Challenge.global_uniqueness40
#print axioms Thomson.N11Challenge.thomson_eleven_complete40
#check Thomson.N11Challenge.thomson_eleven_complete40
