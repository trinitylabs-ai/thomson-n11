import GraphStarHeadroom
import GraphStarMintBook
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Plate
def itemCheck {i : ℕ} (t : Tables i) (f : Catalogue) (v : List Vec) (j : ℕ) :=
  if h : j < t.block.blocks.length then
    small j (f.atSlot j) t.block.blocks[j] (row v j)
  else false
theorem byRows {i : ℕ} {t : Tables i} {f : Catalogue} {v : List Vec}
    {n : ℕ} (len : t.block.blocks.length = n)
    (h : (List.range n).all (itemCheck t f v) = true) : matched t f v = true := by
  apply List.all_eq_true.mpr
  intro j _
  have hi := j.isLt
  have hs := List.all_eq_true.mp h j.val (List.mem_range.mpr (hi.trans_eq len))
  rw [itemCheck,dif_pos hi] at hs
  exact hs
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.byRows
