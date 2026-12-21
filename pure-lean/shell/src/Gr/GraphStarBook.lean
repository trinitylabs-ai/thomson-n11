import GraphStarReady
import GraphStarShape
import GraphStarJoint
import GraphStarSquares
import PriceCodec725

/- All 357..384 local cones per price. Each block chooses a vector on the
   physical configuration. A skipped malformed window contributes the empty
   arm and cannot be credited in the final signed sum. -/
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

open Thomson.Label725 G725Local

def capL : ℤ := 8383007653180687 * 2^19
def capH (a : Fact) : ℤ :=
  if isEdge Face725 a.i a.j then 1762276902914721 * 2^22 else 2*Laurent725.Q
def leftL (b : Bool) (l : ℤ) := if b then l else min capL l
def rightH (b : Bool) (a : Fact) (h : ℤ) := if b then h else max (capH a) h

def blockUnit : ℕ := 2^(72+64+64)
def locTerm (d : Packet) (u : Slot) (b : PanelGrid) (num : ℕ) (inv tight : Bool) : Arm :=
  match u with
  | .bounded _ => (1,[])
  | .chord a z l h _ =>
     let L := leftL tight l
     let H := rightH tight a h
     if windowOk d a z l h L H then
       contract b (vectorL a.i a.j inv L H Laurent725.Q) num (blockUnit*2^144)
     else (1,[])

theorem locPos {p : Config} {x : ℕ → ℝ} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) {d : Packet} (hd : Supports p d.domain) (u : Slot)
    (b : PanelGrid) (hb : IntTrace.Good b.A b.d) (num : ℕ) (inv tight : Bool) :
    0 ≤ Thomson.Radix.Collection.price x (locTerm d u b num inv tight) := by
  cases u with
  | bounded _ => simp [locTerm,Thomson.Radix.Collection.price,Thomson.Radix.value]
  | chord a z l h _ =>
    simp only [locTerm]
    split
    next h => exact contracted _ _ _ _ _ hb (windowCols hp hx one hd h inv)
    next => simp [Thomson.Radix.Collection.price,Thomson.Radix.value]

def localTerm (d : Packet) (r : Array725.Line) (b : PanelGrid) (num : ℕ) : Atom → Arm
  | .loc i j inv tight => locTerm d (localSlot d.domain r.ps (9*(11*i+j))) b num inv tight
  | .hankel i j inv => contract b (vectorH (ix i) (ix j) inv) num blockUnit
  | .face f k => contract b (faceV d f k) num (blockUnit*scaleN.toNat^2)
  | .star a k => contract b (poleV a k) num (blockUnit * (if k = 2 then 2 else 1))
  | .harmonic l => contract b (jointV l) num (blockUnit*8)

theorem termPos {p : Config} {n : ℕ → Dir} {d : Packet} {s : Scale}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (hx : rooted p (applySlot (routed s) p n))
    (r : Array725.Line) (b : PanelGrid) (hb : IntTrace.Good b.A b.d)
    (num : ℕ) (t : Atom) (ht : okAtom t = true) :
    0 ≤ Thomson.Radix.Collection.price (applySlot (routed s) p n) (localTerm d r b num t) := by
  cases t with
  | loc i j inv tight => exact locPos hp hx rfl hd _ b hb num inv tight
  | hankel i j inv =>
    obtain ⟨l,h⟩ := (of_decide_eq_true ht : i < j ∧ j < 11)
    exact contracted _ _ _ _ _ hb (hcol hp hx rfl (ok_ix l h) inv)
  | face f k => exact contracted _ _ _ _ _ hb (faceCol hp hd s f k)
  | star a k => exact contracted _ _ _ _ _ hb (poleCol hp s n a k)
  | harmonic l => exact contracted _ _ _ _ _ hb (jointCol hp hn s l (of_decide_eq_true ht))

def atomAt (e : Entry) (j : ℕ) := ((layout e.n)[j]?).getD (.harmonic 1)
def localList (d : Packet) (r : Array725.Line) (e : Entry) : List Arm :=
  let tape := PriceCodec725.tape e.idx
  (List.finRange e.codes.length).map fun j =>
    localTerm d r (readLocal e.fmt e.codes[j]) (Capsule725.get tape j.val) (atomAt e j.val)

theorem nonnegative_list (x : ℕ → ℝ) {α : Type} (vs : List α) (f : α → Arm)
    (h : ∀ v, 0 ≤ Thomson.Radix.Collection.price x (f v)) :
    0 ≤ Collection.total x (vs.map f) := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih => rw [List.map_cons,Collection.total]; exact add_nonneg (h _) ih

theorem localListPos {p : Config} {n : ℕ → Dir} {d : Packet} {s : Scale}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (hx : rooted p (applySlot (routed s) p n))
    (r : Array725.Line) (e : Entry) (he : e ∈ G725Local.entries) :
    0 ≤ Collection.total (applySlot (routed s) p n) (localList d r e) := by
  unfold localList
  refine nonnegative_list _ _ _ ?_
  intro j
  obtain ⟨a,ha,hb,_,hg⟩ := placed he j.isLt
  simp only [atomAt,ha,Option.getD_some]
  exact termPos hp hn hd hx r _ (certLocal hg) _ a hb

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.localListPos
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.termPos
