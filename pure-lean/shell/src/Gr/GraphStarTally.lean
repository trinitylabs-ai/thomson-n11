import GraphStarPacking
import GraphStarFrame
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

open Thomson.G725 Thomson.Label725
namespace Plate
open ExactSoc
open Star (ChannelRow)
abbrev Deck := List (ChannelRow × Stencil)
def countOK : List Tail → Deck → Bool
  | t::ts, (_,z)::ds => decide (t.n ≤ z.columns.length) && countOK ts ds
  | _,_ => true
def lineSum : List Tail → Deck → Digits.Sum
  | t::ts, (c,z)::ds => Digits.add (bookItem c t z) (lineSum ts ds)
  | _,_ => Digits.none
def legalAll (u : Digits.Code) (b : ℕ) (s : Deck) : Prop :=
  ∀ y ∈ s, legal u b y.1 y.2
def charge (x : ℕ → ℝ) : List Tail → Deck → ℝ
  | t::ts, (c,_)::ds => Thomson.Radix.value x (Project.receipt c t) + charge x ts ds
  | _,_ => 0
theorem lineOK {u : Digits.Code} {b : ℕ} (x : ℕ → ℝ) (ts : List Tail) (ds : Deck)
    (h : legalAll u b ds) (ok : countOK ts ds = true) :
    Digits.Holds (u.arg x) b (lineSum ts ds) (charge x ts ds) := by
  induction ts generalizing ds with
  | nil => exact Digits.Holds.zero
  | cons t ts ih =>
    cases ds with
    | nil => exact Digits.Holds.zero
    | cons a ds =>
      obtain ⟨c,z⟩ := a
      rw [countOK,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact (itemOK (h _ List.mem_cons_self) x t ok.1).plus
        (ih ds (fun y hy => h y (List.mem_cons_of_mem _ hy)) ok.2)
theorem invoice (x : ℕ → ℝ) (r : Record) (ts : List Tail) (ds : Deck) :
    Collection.total x (List.zipWith (Project.paidTail r) ts (ds.map Prod.fst)) =
      (1100:ℝ) * charge x ts ds / (Project.baseDen * r.d : ℕ) := by
  induction ts generalizing ds with
  | nil => simp [Collection.total,charge]
  | cons t ts ih =>
    cases ds with
    | nil => simp [Collection.total,charge]
    | cons a ds =>
      obtain ⟨c,z⟩ := a
      rw [List.map_cons,List.zipWith,Collection.total,ih,charge,
        Thomson.Radix.Collection.price,Project.paidTail,scaleRead,mul_add,add_div]
      norm_num

def pay1 (r : Record) (v : Vec) : List Arm := [(Project.baseDen*r.d,scaleVec 1100 v)]
theorem paidOnce {u : Digits.Code} {b : ℕ} {s : Deck}
    (h : legalAll u b s) (he : s.map Prod.fst = Star.original)
    {i : ℕ} (t : Tables i) {v : Vec} (ok : countOK t.soc.ch s = true)
    (hs : Digits.same b (lineSum t.soc.ch s) (Digits.line u b v) = true) :
    tailMatch t (pay1 t.soc v) := by
  intro p _
  have eq := (lineOK (Four.sample p) _ s h ok).eq (spelled _ _ _ _) hs
  rw [Project.pack,←he,invoice,eq,pay1,Collection.total,Collection.total,add_zero,
    Thomson.Radix.Collection.price,scaleRead]
  norm_num
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.paidOnce
