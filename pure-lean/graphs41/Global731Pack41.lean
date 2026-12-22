import Global731Pack40
import Pack41

namespace Thomson.R731
open Thomson.DelaunayHandoff N11ArchiveKernel
open Thomson.Graph18.Joined
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Every remaining registered ID belongs to the remaining large cell {1155}
or the two priced cells {724, 726} after subtracting Pack41. -/
theorem remainingPack41 :
    remaining3 = ((nine \ certified41) ∪ (plainLarge \ certified41)) ∪
      (withRow \ certified41) ∧
    plainLarge \ certified41 = {1155} := by
  decide +kernel

open ThomsonN11ChartData ThomsonN11Stationarity in
theorem global731Pack41 (large1155 : Plain {1155}) (priced : RowsFor withRow) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) := by
  apply afterVerified certified41 energy41
  · have h : nine \ certified41 = ∅ := by decide +kernel
    rw [h]
    simp [Plain]
  · rw [remainingPack41.2]
    exact large1155
  · intro g hg
    exact priced g (Finset.mem_sdiff.mp hg).1

end Thomson.R731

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
#print axioms Thomson.Graph18.Joined.energy725
#print axioms Thomson.Graph18.Joined.partition41
#print axioms Thomson.Graph18.Joined.energy41
#print axioms Thomson.Graph18.Joined.complete41
#print axioms Thomson.Graph18.Joined.rest3
#print axioms Thomson.R731.remainingPack41
#print axioms Thomson.R731.global731Pack41
#check Thomson.R731.global731Pack41
