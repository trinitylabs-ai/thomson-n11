import GraphStarBV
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

namespace Harm
theorem pass0 : test 0 9 = true := by decide +kernel
theorem pass1 : test 1 8 = true := by decide +kernel
theorem pass2 : test 2 7 = true := by decide +kernel
theorem pass3 : test 3 6 = true := by decide +kernel
theorem pass4 : test 4 5 = true := by decide +kernel
end Harm
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Harm.pass4
