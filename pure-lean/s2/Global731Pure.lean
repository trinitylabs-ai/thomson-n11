import Graph30Joint
import CapCeil.Ceilings
import Global731S2

/- Covering radius and the second moment are supplied by the kernel-checked
   proofs. No tail band beyond 1170599/1600000 is used. The three graph
   premises cover nine small cells, two large cells and two priced cells. -/
namespace Thomson.R731
open Thomson.DelaunayHandoff N11ArchiveKernel

open ThomsonN11ChartData ThomsonN11Stationarity in
theorem global731Pure (unported : Plain nine) (plain : Plain plainLarge)
    (pricedGraphs : RowGraphs) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global731S2 Thomson.CapCeil.physical_rows unported plain pricedGraphs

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
#check Thomson.R731.physicalS2
#check Thomson.R731.global731Pure
