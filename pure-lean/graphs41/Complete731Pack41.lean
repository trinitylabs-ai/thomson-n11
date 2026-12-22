import Complete731Pack40
import Global731Pack41

/-!
Reduction of the full eleven-point optimality and uniqueness target to
G1155 (`Plain {1155}`) and the two SiteCuts exclusions (`G724` and `G726`).
G725 (`41/44`) is discharged unconditionally in the pure Lean 4.29.1 kernel.
-/
namespace Thomson.R731
open Thomson.DelaunayHandoff Thomson.Graph18.Joined N11ArchiveKernel
open Thomson.N11Challenge
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem competitiveInside41 (large1155 : Plain {1155}) (priced : RowsFor withRow)
    (p : Configuration 11) (hp : Competitive p) : WithinRadius radius p := by
  apply competitiveInside40 _ priced p hp
  have hpl : plainLarge = {725, 1155} := by decide +kernel
  rw [hpl]
  intro g hg q hq hc
  rcases Finset.mem_insert.mp hg with h725 | h1155
  · subst g
    exact (energy725 q hc).not_ge hq.2.2.2
  · exact large1155 g h1155 q hq hc

theorem uniquenessInputs41 (large1155 : Plain {1155}) (priced : RowsFor withRow) :
    RootCover.ExternalBands ∧ Assembly.ExteriorReceipts := by
  apply uniquenessInputs40 _ priced
  have hpl : plainLarge = {725, 1155} := by decide +kernel
  rw [hpl]
  intro g hg q hq hc
  rcases Finset.mem_insert.mp hg with h725 | h1155
  · subst g
    exact (energy725 q hc).not_ge hq.2.2.2
  · exact large1155 g h1155 q hq hc

end Thomson.R731

namespace Thomson.N11Challenge
open Thomson.DelaunayHandoff ThomsonN11ChartData Thomson.R731
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem global_optimality41 (large1155 : Plain {1155}) (priced : RowsFor withRow) :
    GlobalOptimality := by
  obtain ⟨y, w, hmin⟩ := global731Pack41 large1155 priced
  intro z hz
  rw [N11Root.root_eq hz.1 hz.2 w.tiny w.gradient]
  exact hmin

theorem global_uniqueness41 (large1155 : Plain {1155}) (priced : RowsFor withRow) :
    GlobalUniqueness := by
  obtain ⟨bands, ext⟩ := uniquenessInputs41 large1155 priced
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

/-- Conditional only on G1155, and on the two exclusions using SiteCuts for G724 and G726. -/
theorem thomson_eleven_complete41 (large1155 : Plain {1155}) (priced : RowsFor withRow) :
    CompleteTarget :=
  ⟨parameter_exists_unique, global_optimality41 large1155 priced, global_uniqueness41 large1155 priced⟩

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
#print axioms Thomson.Graph18.Joined.energy725
#print axioms Thomson.Graph18.Joined.partition41
#print axioms Thomson.Graph18.Joined.energy41
#print axioms Thomson.Graph18.Joined.complete41
#print axioms Thomson.Graph18.Joined.rest3
#print axioms Thomson.R731.remainingPack41
#print axioms Thomson.R731.global731Pack41
#print axioms Thomson.R731.competitiveInside41
#print axioms Thomson.R731.uniquenessInputs41
#print axioms Thomson.N11Challenge.global_optimality41
#print axioms Thomson.N11Challenge.global_uniqueness41
#print axioms Thomson.N11Challenge.thomson_eleven_complete41
#check Thomson.N11Challenge.thomson_eleven_complete41
