import GraphStarForeign
import GraphStarTests7
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Foreign

theorem valid : CheckedBV := by
  intro k hk
  interval_cases k
  · exact Harm.pass0
  · exact Harm.pass1
  · exact Harm.pass2
  · exact Harm.pass3
  · exact Harm.pass4
  · exact Harm.pass5
  · exact Harm.pass6
  · exact Harm.pass7

theorem both {p : Config} (hp : physical p Face725) {i : ℕ} (t : Tables i) :
    0 ≤ Collection.total (Average.μ p) (book t forPairs) +
        Collection.total (Four.sample p) (book t forThree) :=
  add_nonneg (pairs hp t) (triples hp t valid)

end Foreign
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Foreign.both
