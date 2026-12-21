import GraphStarOutlayPieces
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

namespace Spread
/-- Signed integer at a fixed point of the radix. Chunks are short so the
kernel can share the decoded list without constructing huge shifted Nats. -/
def chunk (w : ℕ) : ℕ → ℕ → Vec
  | 0,_ => []
  | n+1,x =>
    if x = 0 then []
    else (x % 2^40, (((x >>> 40) % 2^(w+1) : ℕ) : ℤ) - (2^w:ℕ)) ::
      chunk w n (x >>> (41+w))
def unpack (d w : ℕ) (pages : List ℕ) : Arm :=
  (d,pages.flatMap (chunk w 16))
theorem proofAt (d : ℕ) (v : List Arm) (i n : ℕ) (a : Arm)
    (h : check d (slice v i n) a = true) :
    priced (slice v i n) [a] := check_ok _ _ _ h
theorem asPrice {orig xs : List Arm} {d : Packet} {s : Scale} {n : ℕ}
    (len : orig.length = n) (he : priced (slice orig 0 n) xs) (ok : Balance.settled d s xs) :
    Balance.settled d s orig := replaceAll len he (fun _ => rfl) ok
theorem pricedAppend {v w u t : List Arm} (a : priced v u) (b : priced w t) :
    priced (v++w) (u++t) := by
  intro x
  rw [append_prices, append_prices, a x,b x]
theorem pricedTrans {v w u : List Arm} (a : priced v w) (b : priced w u) :
    priced v u := fun x => (a x).trans (b x)
theorem pricedId (l : List Arm) : priced l l := fun _ => rfl
end Spread
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.asPrice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.proofAt
