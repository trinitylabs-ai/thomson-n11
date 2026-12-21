import GraphStarOutlayOrder
import GraphStarOptions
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

open Thomson.Label725 G725Local Normals
namespace Direct
open Overlay
def makeHank (w : Which) (b : Bool) (i j : ℕ) : Vec :=
  let r := w.digit
  let t := List.replicate (i+j) r
  if b then termsFast [(t,-w.l*w.h),(r::t,(w.l+w.h)*U0),(r::r::t,-((U0:ℤ)^2))]
  else termsFast [(t,(U0:ℤ)^2)]
theorem makeHankE : makeHank = Overlay.hank := by
  unfold makeHank Overlay.hank; rw [termsFastE]
def makeCharge (k : FaceId) (u : Vertex) (t : ℤ) (i j : ℕ) :=
  let v := (loop i).val+(loop j).val
  let g := htD k
  let l := sn u k
  let a : ℤ := 12/((v:ℤ)+1)
  let b : ℤ := 12/((v:ℤ)+2)*t
  termsFast [(List.replicate (v+1) g,a),(List.replicate (v+1) l,-a),
    (List.replicate (v+2) g,b),(List.replicate (v+2) l,-b)]
theorem makeChargeE : makeCharge = Overlay.charge := by
  unfold makeCharge Overlay.charge; rw [termsFastE]
def makeExtra (b : GlobalGram.Block) (v : ℕ) : Overlay.Mode → Arm
  | .normal w t => contract (readGlobal b) (makeHank w t) v (blockUnit*U0^2)
  | .empty k u t _ => contract (readGlobal b) (makeCharge k u t) v (blockUnit*12)
theorem makeExtraE : makeExtra = Overlay.extra := by
  funext b v a; cases a <;> simp only [makeExtra,Overlay.extra,makeHankE,makeChargeE]
def makeReserve (b : GlobalGram.Bundle) (f : ℕ → ℕ × Overlay.Mode) :=
  (List.finRange b.blocks.length).map fun j =>
    makeExtra b.blocks[j] (f j.val).1 (f j.val).2
theorem makeReserveE : makeReserve = Overlay.reserve := by
  unfold makeReserve Overlay.reserve; rw [makeExtraE]
def makeContribute (v : ℕ × Boost) : Arm :=
  (2^64*v.2.base,termsFast (multiples (v.1:ℤ) v.2.words))
theorem makeContributeE : makeContribute = Overlay.contribute := by
  unfold makeContribute Overlay.contribute; rw [termsFastE]
end Direct
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Direct.makeReserveE
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Direct.makeContributeE
